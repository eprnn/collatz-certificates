"""Render a PDF for page inspection and produce indexed four-page contact sheets."""
from argparse import ArgumentParser
from pathlib import Path
import os
import subprocess
from PIL import Image, ImageDraw

def render(pdf, out):
    out.mkdir(parents=True, exist_ok=True)
    subprocess.run([os.environ.get("PDFTOPPM", "pdftoppm"),"-r","115","-png",str(pdf),str(out/"page")],check=True)
    paths=sorted(out.glob("page-*.png"),key=lambda path:int(path.stem.split("-")[-1]))
    for at in range(0,len(paths),4):
        board=Image.new("RGB",(998,1424),"#deddd9")
        draw=ImageDraw.Draw(board)
        for k,path in enumerate(paths[at:at+4]):
            with Image.open(path) as src:
                src.thumbnail((480,680))
                x=12+(k%2)*495; y=24+(k//2)*708
                board.paste(src,(x,y))
                draw.text((x,y-17),f"p. {at+k+1}","black")
        board.save(out/f"sheet-{at//4+1:02}.png")
    print(f"Rendered {len(paths)} pages at 115 dpi.")

if __name__=="__main__":
    p=ArgumentParser(description=__doc__);p.add_argument("pdf",type=Path);p.add_argument("out",type=Path)
    args=p.parse_args();render(args.pdf,args.out)
