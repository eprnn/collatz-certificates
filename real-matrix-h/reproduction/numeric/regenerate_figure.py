"""Run the original figure program on freshly verified literal replay results."""

from datetime import datetime
import json
import os
from pathlib import Path
import runpy
import shutil
import tempfile
from unittest.mock import patch

from matplotlib.figure import Figure


HERE = Path(__file__).resolve().parent
AUTHOR = HERE / "author"
OUT = HERE / "out"


def replay_inputs():
    verified = json.loads((OUT / "replay_pad_words.json").read_text())["rows"]
    runs = []
    for row in verified:
        assert row["final_equals_target"] and row["history_ok"] and row["left_rules"] == 0
        q, j, k, prefix = (row[key] for key in ("q", "j", "k", "W"))
        runs.append({
            "q": q, "j": j, "k": k, "prefix": prefix,
            "ffR": row["ffR"], "tttR": row["tttR"], "carries": row["carries"],
            "left_rules": row["left_rules"], "label": f"q={q}\n({j},{k}) {prefix}",
        })
    replay_bytes = (json.dumps(runs, indent=2) + "\n").encode()
    assert replay_bytes == (AUTHOR / "data" / "replays_q345.json").read_bytes()
    return replay_bytes


def generate():
    savefig = Figure.savefig

    def save_with_source_timestamp(figure, path, *args, **kwargs):
        epoch = os.environ.get("SOURCE_DATE_EPOCH")
        if Path(path).suffix == ".pdf" and epoch is not None:
            # Use local wall time to keep the archived PDF's serialized offset.
            kwargs["metadata"] = {"CreationDate": datetime.fromtimestamp(int(epoch))}
        return savefig(figure, path, *args, **kwargs)

    with tempfile.TemporaryDirectory(prefix="hfigure_") as scratch:
        working_copy = Path(scratch)
        script = working_copy / "make_figures.py"
        shutil.copyfile(AUTHOR / script.name, script)
        data = working_copy / "data"
        data.mkdir()
        (data / "replays_q345.json").write_bytes(replay_inputs())
        with patch.object(Figure, "savefig", save_with_source_timestamp):
            runpy.run_path(str(script), run_name="__main__")
        summary = data / "figure1_summary.json"
        assert summary.read_bytes() == (AUTHOR / "data" / summary.name).read_bytes()
        shutil.copyfile(summary, OUT / summary.name)
        for figure in (working_copy / "figs").iterdir():
            shutil.copyfile(figure, OUT / figure.name)
    print(f"Verified the author data and regenerated Figure 1 in {OUT}")


if __name__ == "__main__":
    if not __debug__:
        raise SystemExit("Run without Python optimization so exact checks remain active.")
    generate()
