#!/usr/bin/env python3
"""Convert the manuscript to editable LaTeX and compile offline."""

import argparse
import hashlib
import json
import os
from pathlib import Path
import re
import shutil
import subprocess
import tempfile


ROOT = Path(__file__).resolve().parent
TABLE_WIDTHS = {
    ("One-line summary", "System", "Lean declaration(s)", "Public file (tag)"):
        (0.36, 0.11, 0.30, 0.23),
    ("Scan program", "Search domain", "Links found"): (0.16, 0.39, 0.45),
}

PREAMBLE = r"""
\documentclass[11pt]{article}
\DeclareFontFamily{TU}{manuscriptroman}{}
\DeclareFontShape{TU}{manuscriptroman}{m}{n}{<-> \UnicodeFontFile{lmroman10-regular}{-liga}}{}
\DeclareFontShape{TU}{manuscriptroman}{m}{it}{<-> \UnicodeFontFile{lmroman10-italic}{-liga}}{}
\DeclareFontShape{TU}{manuscriptroman}{b}{n}{<-> \UnicodeFontFile{lmroman10-bold}{-liga}}{}
\DeclareFontShape{TU}{manuscriptroman}{b}{it}{<-> \UnicodeFontFile{lmroman10-italic}{-liga;embolden=2}}{}
\DeclareFontFamily{TU}{manuscriptmono}{\hyphenchar\font=-1}
\DeclareFontShape{TU}{manuscriptmono}{m}{n}{<-> \UnicodeFontFile{lmmono10-regular}{}}{}
\DeclareFontShape{TU}{manuscriptmono}{m}{it}{<->ssub*manuscriptmono/m/n}{}
\DeclareFontShape{TU}{manuscriptmono}{b}{n}{<->ssub*manuscriptmono/m/n}{}
\DeclareFontShape{TU}{manuscriptmono}{b}{it}{<->ssub*manuscriptmono/m/n}{}
\DeclareFontFamily{OT1}{manuscriptsans}{}
\DeclareFontShape{OT1}{manuscriptsans}{m}{n}{<-> cmss8}{}
\renewcommand{\sffamily}{\fontencoding{OT1}\fontfamily{manuscriptsans}\selectfont}
\renewcommand{\encodingdefault}{TU}
\renewcommand{\rmdefault}{manuscriptroman}
\renewcommand{\ttdefault}{manuscriptmono}
\renewcommand{\textquotesingle}{\char39\relax}
\usepackage{research-paper}
\usepackage{array,booktabs,etoolbox,graphics}
% The abstract points to the native section destination at the full, late statement.
\renewcommand{\ResearchAbstractDisclosure}{AI systems contributed. See the%
  \space\hyperref[authorship-ai-contributions-and-verification-statement]{Authorship, AI Contributions, and Verification Statement}.}
\setcounter{secnumdepth}{0}
\hypersetup{breaklinks=true}
\providecommand{\tightlist}{\setlength{\itemsep}{2pt}\setlength{\parskip}{0pt}}
\providecommand{\llbracket}{\mathopen{\ResearchMathText{27E6}{[\mkern-3mu[}}}
\providecommand{\rrbracket}{\mathclose{\ResearchMathText{27E7}{]\mkern-3mu]}}}
\tolerance=2800
\emergencystretch=3em
\relpenalty=180
\binoppenalty=300
\newcommand{\ResearchCode}[1]{\texttt{#1}}
\newcommand{\ResearchLongCode}[1]{{\small\texttt{#1}}}
\newcommand{\ResearchCodeSpace}{\penalty0\relax\space}
\newcommand{\ResearchCodeBreak}{\penalty120\relax}
% These two Computer Modern slots lack their Unicode values in the PDF text map.
\newcommand{\ResearchMathText}[2]{%
  \special{pdf:literal direct /Span << /ActualText <FEFF#1> >> BDC}%
  #2\special{pdf:literal direct EMC}}
\let\ResearchMathDiamond\diamond
\renewcommand{\diamond}{\mathbin{\ResearchMathText{22C4}{\ResearchMathDiamond}}}
\let\ResearchMathPreceq\preceq
\renewcommand{\preceq}{\mathrel{\ResearchMathText{2AAF}{\ResearchMathPreceq}}}
\let\ResearchMathMapsto\mapsto
\renewcommand{\mapsto}{\mathrel{\ResearchMathText{21A6}{\ResearchMathMapsto}}}
\let\ResearchMathBlackboard\mathbb
\renewcommand{\mathbb}[1]{%
  \if\relax\detokenize{#1}\relax\else
    \ifstrequal{#1}{N}{\ResearchMathText{2115}{\ResearchMathBlackboard{N}}}{%
    \ifstrequal{#1}{R}{\ResearchMathText{211D}{\ResearchMathBlackboard{R}}}{%
    \ifstrequal{#1}{A}{\ResearchMathText{D835DD38}{\ResearchMathBlackboard{A}}}{%
      \ResearchMathBlackboard{#1}}}}%
  \fi}
\let\ResearchMathNot\not
\renewcommand{\not}[1]{\ifx#1\le\nleq\else\ResearchMathNot#1\fi}
\newsavebox{\ResearchMathBox}
\newcommand{\ResearchEquation}[1]{%
  \sbox{\ResearchMathBox}{$\displaystyle #1$}%
  \ifdim\wd\ResearchMathBox>\linewidth
    \resizebox{\linewidth}{!}{\usebox{\ResearchMathBox}}%
  \else
    \usebox{\ResearchMathBox}%
  \fi}
\newenvironment{ResearchTable}{%
  \par\addvspace{\intextsep}\noindent
  \begin{minipage}{\linewidth}\centering\small%
  \setlength{\tabcolsep}{4pt}\renewcommand{\arraystretch}{1.2}%
}{%
  \end{minipage}\par\addvspace{\intextsep}%
}
\newenvironment{ResearchTrace}{\par\begingroup\small}{\endgroup}
"""


def run_text(args, data):
    return subprocess.check_output(args, input=data, text=True, encoding="utf-8")


def raw(kind, latex):
    return {"t": kind, "c": ["latex", latex]}


def strings(nodes):
    return "".join(node["c"] if node["t"] == "Str" else " " for node in nodes)


def tex_code(value):
    escapes = {
        "\\": r"\textbackslash{}", "{": r"\{", "}": r"\}", "$": r"\$",
        "%": r"\%", "&": r"\&", "#": r"\#", "_": r"\_",
        "^": r"\textasciicircum{}", "~": r"\textasciitilde{}",
        "<": r"\textless{}", ">": r"\textgreater{}",
        "'": r"\char39{}", '"': r"\char34{}", "-": "{-}", " ": r"\ResearchCodeSpace{}",
    }
    split_after = set()
    is_command = re.match(r"^(?:(?:bash|lean|sha256sum)\s|#(?:check|print)\s|--)", value)
    for token in re.finditer(r"[^ ]+", value):
        word = token[0]
        if is_command or word.startswith("-"):
            continue
        for match in re.finditer(r"[./_]|[a-z](?=[A-Z])", word):
            if 1 < match.end() < len(word) - 1:
                split_after.add(token.start() + match.end())
        if re.fullmatch(r"[a-f0-9]{32,64}", word):
            split_after.update(range(token.start() + 8, token.end() - 3, 8))
    macro = r"\ResearchLongCode{" if " " in value and len(value) > 85 else r"\ResearchCode{"
    literal = macro + "".join(
        escapes.get(character, character) + (r"\ResearchCodeBreak{}" if index in split_after else "")
        for index, character in enumerate(value, 1)
    ) + "}"
    if is_command:
        # Keep a complete replay command on one line for verbatim PDF copying.
        return r"\mbox{" + literal + "}"
    if re.fullmatch(r"https://[a-zA-Z0-9._~:/@+-]+", value):
        return r"\href{" + value + "}{" + literal + "}"
    doi = value.removeprefix("doi:")
    if re.fullmatch(r"10\.\d{4,9}/[a-zA-Z0-9._;()/:+-]+", doi):
        return r"\href{https://doi.org/" + doi + "}{" + literal + "}"
    return literal


def transform(value):
    if isinstance(value, list):
        return [transform(item) for item in value]
    if not isinstance(value, dict):
        return value
    node_type = value.get("t")
    if node_type == "Str" and re.search("[–—]", value["c"]):
        inlines = [
            raw("RawInline", {"–": r"\textendash{}", "—": r"\textemdash{}"}[part])
            if part in {"–", "—"} else {"t": "Str", "c": part}
            for part in re.split("([–—])", value["c"]) if part
        ]
        return {"t": "Span", "c": [["", [], []], inlines]}
    if node_type == "Code":
        return raw("RawInline", tex_code(value["c"][1]))
    if node_type == "Math" and value["c"][0]["t"] == "DisplayMath":
        expression = value["c"][1]
        if not re.search(r"\\begin\{(?:align|gather|multline)\*?\}", expression):
            return raw("RawInline", "\\[\\ResearchEquation{" + expression + "}\\]")
    if node_type == "Table":
        header = tuple(
            strings(cell[4][0]["c"]) for cell in value["c"][3][1][0][1]
            if cell[4] and cell[4][0]["t"] in {"Plain", "Para"}
        )
        if header in TABLE_WIDTHS:
            value["c"][2] = [
                [spec[0], {"t": "ColWidth", "c": width}]
                for spec, width in zip(value["c"][2], TABLE_WIDTHS[header])
            ]
    return {name: transform(item) for name, item in value.items()}


def assemble(document):
    blocks = [block for block in document["blocks"] if block["t"] != "HorizontalRule"]
    title, byline, abstract, *body = blocks
    if title["t"] != "Header" or title["c"][0] != 1 or byline["t"] != "Para":
        raise ValueError("Expected a level-one title followed by the byline and date.")
    author, separator, *date = byline["c"]
    if author["t"] != "Strong" or separator["t"] != "LineBreak" or not date:
        raise ValueError("Expected a bold byline, hard line break and dateline.")
    if abstract["t"] != "Header" or strings(abstract["c"][2]) != "Abstract":
        raise ValueError("Expected the Abstract heading immediately after the dateline.")
    title_nodes = title["c"][2]
    output = [{
        "t": "Plain",
        "c": [
            raw("RawInline", r"\hypersetup{pdftitle={"), *title_nodes,
            raw("RawInline", "},pdfauthor={"), *author["c"], raw("RawInline", "}}"),
            raw("RawInline", "\n" + r"\ResearchTitle{"), *title_nodes,
            raw("RawInline", "}{}{"), *author["c"], raw("RawInline", "}{"),
            *date, raw("RawInline", "}"),
        ],
    }, raw("RawBlock", r"\begin{abstract}")]
    in_abstract = True
    for block in body:
        if block["t"] == "Header":
            if in_abstract:
                output.append(raw("RawBlock", r"\end{abstract}"))
                in_abstract = False
            block["c"][0] = max(1, block["c"][0] - 1)
            if strings(block["c"][2]) == "References":
                # Keep the final reference list together at the normal body size.
                output.append(raw("RawBlock", r"\renewcommand{\tightlist}{\setlength{\itemsep}{0pt}\setlength{\parskip}{0pt}}"))
        if block["t"] == "Table":
            # Keep the manuscript's adjacent caption and table in the same page block.
            prior = output[-1]
            if prior["t"] == "Para" and prior["c"][0]["t"] == "Strong" and (
                strings(prior["c"][0]["c"]).startswith("Table ")
            ):
                output.insert(-1, raw("RawBlock", r"\begin{ResearchTable}"))
                output.append(raw("RawBlock", r"\par\smallskip"))
            else:
                output.append(raw("RawBlock", r"\begin{ResearchTable}"))
        if block["t"] == "CodeBlock":
            output.append(raw("RawBlock", r"\begin{ResearchTrace}"))
        output.append(block)
        if block["t"] == "Table":
            output.append(raw("RawBlock", r"\end{ResearchTable}"))
        if block["t"] == "CodeBlock":
            output.append(raw("RawBlock", r"\end{ResearchTrace}"))
    if in_abstract:
        output.append(raw("RawBlock", r"\end{abstract}"))
    document["blocks"] = transform(output)
    return document


def convert_table(match):
    columns, content = match.groups()
    columns = re.sub(
        r"\(\\linewidth - (\d+)\\tabcolsep\) \* \\real\{([.\d]+)\}",
        lambda width: (
            r"\dimexpr " + width[2] + r"\linewidth-"
            + str(round(int(width[1]) * float(width[2]), 5)) + r"\tabcolsep\relax"
        ),
        columns,
    )
    content = content.replace("\\endhead\n\\bottomrule\\noalign{}\n\\endlastfoot\n", "")
    return "\\begin{tabular}" + columns + content + "\\bottomrule\n\\end{tabular}"


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("source", type=Path)
    parser.add_argument("--sha256", required=True, help="Frozen source's reference SHA-256.")
    parser.add_argument("--jobname", default="paper")
    parser.add_argument("--pandoc", default=os.environ.get("PANDOC", "pandoc"))
    parser.add_argument("--tectonic", default=os.environ.get("TECTONIC", "tectonic"))
    parser.add_argument("--cache", type=Path, help="Override the Tectonic XDG cache root.")
    parser.add_argument("--bundle", type=Path, default=os.environ.get("TECTONIC_BUNDLE"),
                        help="Optional offline Tectonic bundle.")
    args = parser.parse_args()
    if not re.fullmatch(r"[a-zA-Z0-9][a-zA-Z0-9_-]*", args.jobname):
        parser.error("--jobname must be a plain basename")
    source = args.source.read_bytes()
    source_digest = hashlib.sha256(source).hexdigest()
    if source_digest != args.sha256:
        parser.error(f"Source SHA-256 differs from frozen digest: {source_digest}")
    copy = ROOT / args.source.name
    if copy.exists() and copy.read_bytes() != source:
        parser.error(f"Different source already exists at {copy}")
    if not copy.exists():
        copy.write_bytes(source)

    parsed = run_text([args.pandoc, "--from=markdown-smart+lists_without_preceding_blankline", "--to=json"], source.decode())
    body = run_text(
        [args.pandoc, "--from=json", "--to=latex", "--wrap=none", "--syntax-highlighting=none"],
        json.dumps(assemble(json.loads(parsed))),
    )
    body = re.sub(
        r"\{\\def\\LTcaptype\{none\} [^\n]*\n\\begin\{longtable\}\[\](.*?)(\n\\toprule.*?\n)\\end\{longtable\}\n\}",
        convert_table, body, flags=re.DOTALL,
    )
    if r"\begin{longtable}" in body:
        raise ValueError("Unsupported table shape in Pandoc output.")
    tex_source = (
        "% Markdown SHA-256: " + source_digest + "\n" + PREAMBLE.lstrip()
        + "\\begin{document}\n" + body + "\\end{document}\n"
    )
    env = os.environ.copy()
    env.setdefault("SOURCE_DATE_EPOCH", "1796688000")
    if args.cache is not None:
        env["XDG_CACHE_HOME"] = str(args.cache.resolve())
    with tempfile.TemporaryDirectory(prefix=".build-", dir=ROOT) as directory:
        stage = Path(directory)
        tex = stage / (args.jobname + ".tex")
        tex.write_text(tex_source, encoding="utf-8")
        shutil.copyfile(ROOT / "research-paper.sty", stage / "research-paper.sty")
        command = [args.tectonic, "--only-cached", "--untrusted", "--keep-logs"]
        if args.bundle:
            command.extend(["--bundle", str(args.bundle.resolve())])
        command.append(tex.name)
        build_log = stage / (args.jobname + ".build.log")
        with build_log.open("w") as log:
            process = subprocess.run(
                command, cwd=stage, env=env, stdout=log, stderr=subprocess.STDOUT,
            )
        if process.returncode:
            failure = ROOT / (args.jobname + ".failed.log")
            build_log.replace(failure)
            raise SystemExit(f"Tectonic exited with {process.returncode}. See {failure.name}.")
        for suffix in (".tex", ".log", ".build.log", ".pdf"):
            artifact = stage / (args.jobname + suffix)
            artifact.replace(ROOT / artifact.name)
    print(ROOT / (args.jobname + ".pdf"))


if __name__ == "__main__":
    main()
