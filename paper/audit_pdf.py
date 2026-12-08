"""Audit printed literals, references and geometry against the preserved Markdown."""
import argparse
import collections
import hashlib
import json
import os
from pathlib import Path
import re
import subprocess
import unicodedata
import xml.etree.ElementTree as ET


def normalized(s):
    return unicodedata.normalize("NFKC", s).replace("\u00ad", "")


def packed(s):
    return "".join(normalized(s).split())


def nodes(tree, kind):
    if isinstance(tree, dict):
        if tree.get("t") == kind:
            yield tree["c"]
        for value in tree.values():
            yield from nodes(value, kind)
    if isinstance(tree, list):
        for value in tree:
            yield from nodes(value, kind)


def command(*args):
    return subprocess.check_output(args)


def disclosure_placement(pdf):
    """Match the entire single-line note and its internal link against the outline."""
    title = "Authorship, AI Contributions, and Verification Statement"
    note = "AI systems contributed. See the " + title + "."
    outline_xml = command(os.environ.get("PDFTOHTML", "pdftohtml"), "-xml", "-i", "-stdout", str(pdf))
    root = ET.fromstring(outline_xml)
    outline = [(item.text.strip(), int(item.attrib["page"])) for item in root.findall("./outline/item")
               if item.text and "page" in item.attrib]
    pages = root.findall("page")
    lines = pages[0].findall("text")
    notes = [line for line in lines if "".join(line.itertext()).strip() == note]
    intro = [line for line in lines if "".join(line.itertext()).strip() == "1. Introduction"]
    problems = []
    if not outline or outline[0] != ("1. Introduction", 1) or [row[0] for row in outline[-2:]] != [title, "References"]:
        problems.append("The first or final section in the PDF outline differs from the manuscript.")
        return {}, problems
    target_page = outline[-2][1]
    if len(notes) != 1 or len(intro) != 1 or float(notes[0].get("top")) >= float(intro[0].get("top")):
        problems.append("The complete abstract disclosure must occupy one line before the Introduction.")
    else:
        links = notes[0].findall("a")
        if (len(links) != 1 or "".join(links[0].itertext()).strip().rstrip(".") != title
                or links[0].get("href", "").rsplit("#", 1)[-1] != str(target_page)):
            problems.append("The linked full section title does not resolve to the statement page.")
    heading_lines = ["".join(line.itertext()).strip() for line in pages[target_page-1].findall("text")]
    if title not in heading_lines:
        problems.append("The linked page does not contain the full statement heading.")
    return {"abstract_note_lines":len(notes), "introduction_page":1,
            "statement_page":target_page,"references_page":outline[-1][1]}, problems


def audit(markdown, pdf, pandoc):
    source = markdown.read_text()
    ast = json.loads(command(pandoc, "--from=markdown", "--to=json", str(markdown)))
    codes = {entry[1] for entry in nodes(ast, "Code")}
    codewords = {w for block in nodes(ast, "CodeBlock") for w in re.findall(r"L[ft012]+R",block[1])}
    refs = set(re.findall(r"(?m)^\s*[-*] +\*\*\[([A-Za-z]+\d\d)\]\*\*",source))
    tex = " ".join(pdf.with_suffix(".tex").read_text().split())
    source_math = list(nodes(ast, "Math"))
    at = 0
    missing_math = []
    for _, expression in source_math:
        needle = " ".join(expression.split())
        found = tex.find(needle,at)
        if found < 0:
            missing_math.append(needle)
        else:
            at = found + len(needle)
    docs = [command(os.environ.get("PDFTOTEXT", "pdftotext"), opt, str(pdf), "-").decode()
            for opt in ("-raw","-layout")]
    bbox = command(os.environ.get("PDFTOTEXT", "pdftotext"),"-bbox-layout",str(pdf),"-").decode()
    xml = ET.fromstring(re.sub(r"[\x00-\x08\x0b\x0c\x0e-\x1f]","\ufffd",bbox))
    pages = xml.findall(".//{*}page")
    bounds = []
    without_footer = []
    for i, page in enumerate(pages,1):
        width, height = float(page.attrib["width"]), float(page.attrib["height"])
        words = [w for w in page.findall(".//{*}word")
                 if float(w.attrib["yMin"]) < height - 46]
        without_footer.append(" ".join(w.text or "" for w in words))
        for word in words:
            x1, x2 = float(word.attrib["xMin"]), float(word.attrib["xMax"])
            if x1 < 55.0 or x2 > width-55.0:
                bounds.append((i,round(x1,1),round(x2,1),word.text))
    docs.append("\n".join(without_footer))
    compact = [packed(text) for text in docs]
    def missing(items):
        return sorted(item for item in items if not any(packed(item) in doc for doc in compact))
    digests = {s for s in codes if re.fullmatch(r"[a-f0-9]{8,64}",s)}
    locators = set()
    for snippet in codes:
        if snippet.startswith("https://"):
            locators.add(snippet)
        elif snippet.startswith("doi:"):
            locators.add("https://doi.org/"+snippet[4:])
    link_output = command(os.environ.get("PDFINFO", "pdfinfo"),"-url",str(pdf)).decode()
    commands = {s for s in codes if re.match(r"(?:lean |bash |sha256sum |#check |#print )",s)}
    # Each complete command, including ASCII spaces, must copy verbatim from the PDF.
    missing_commands = sorted(s for s in commands if s not in docs[0])
    affil = ["Erno Pirinen", "8 December 2026", "Preprint, not peer reviewed",
             "OpenAI GPT-6.2 Astra", "OpenAI GPT-6.2 Sol", "Anthropic Claude Fable",
             "Anthropic Claude Opus", "Google Gemini Neon"]
    placement, placement_errors = disclosure_placement(pdf)
    result = {"disclosure_placement":placement,"disclosure_placement_errors":placement_errors,
              "source_sha256":hashlib.sha256(markdown.read_bytes()).hexdigest(),
              "pdf_sha256":hashlib.sha256(pdf.read_bytes()).hexdigest(),"pages":len(pages),
              "math_nodes_in_source":len(source_math),"math_missing_in_tex_order":missing_math,
              "illegal_text_extraction_controls":dict(collections.Counter(
                  f"U+{ord(ch):04X}" for ch in docs[0] if ord(ch)<32 and ch not in "\r\n\t\f")),
              "code_spans_distinct":len(codes),"code_missing":missing(codes),
              "digests_distinct":len(digests),"digests_missing":missing(digests),
              "printed_link_destinations":len(locators),
              "link_destinations_missing":sorted(s for s in locators if s not in link_output),
              "commands_distinct":len(commands),"commands_missing":missing_commands,
              "appendix_trace_distinct_words":len(codewords),"trace_words_missing":missing(codewords),
              "reference_keys":len(refs),"reference_keys_missing":missing(refs),
              "front_matter_missing":missing(affil),"out_of_measure":bounds}
    print(json.dumps(result,ensure_ascii=False,indent=2))
    return any(result[k] for k in ("disclosure_placement_errors","code_missing","digests_missing","commands_missing","trace_words_missing","math_missing_in_tex_order",
                                  "out_of_measure","illegal_text_extraction_controls","link_destinations_missing",
                                  "reference_keys_missing","front_matter_missing"))


if __name__ == "__main__":
    parser=argparse.ArgumentParser(description=__doc__)
    parser.add_argument("markdown",type=Path)
    parser.add_argument("pdf",type=Path)
    parser.add_argument("--pandoc",default=os.environ.get("PANDOC", "pandoc"))
    args=parser.parse_args()
    raise SystemExit(audit(args.markdown,args.pdf,args.pandoc))
