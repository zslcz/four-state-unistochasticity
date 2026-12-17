"""Assemble the two reading editions. Requires reportlab and pypdf 6.
Supply CJK fonts using the CJK_REGULAR and CJK_BOLD environment variables.
"""
from io import BytesIO
from math import cos, pi, sin
import os
from pathlib import Path
from reportlab.pdfgen.canvas import Canvas
from reportlab.lib.pagesizes import A4
from reportlab.lib.colors import HexColor
from reportlab.pdfbase import pdfmetrics
from reportlab.pdfbase.ttfonts import TTFont
from pypdf import PdfReader, PdfWriter
from pypdf.annotations import Link
from pypdf.constants import PageLabelStyle

ROOT = Path(__file__).resolve().parent
URL = "https://github.com/zslcz/four-state-unistochasticity"
for key, env, fallback in [("Song", "CJK_REGULAR", "msyh.ttc"), ("Hei", "CJK_BOLD", "msyhbd.ttc")]:
    pdfmetrics.registerFont(TTFont(key, os.getenv(env, "C:/Windows/Fonts/" + fallback)))
navy, teal, light, muted = "#112E42", "#00695F", "#CADEDC", "#48616E"
W, H = A4

def assemble(lang):
    zh = lang == "zh"
    def tr(c, e):
        return c if zh else e
    paper = PdfReader(ROOT / "papers" / "four" / ("star4-" + lang + ".pdf"))
    sequel = PdfReader(ROOT / "papers" / "counterexamples" / ("counterexamples-" + lang + ".pdf"))
    count = len(paper.pages)
    n = count + len(sequel.pages) + 1
    out = BytesIO()
    canvas = Canvas(out, pagesize=A4, invariant=True)
    def put(x, y, text, size, colour=navy, font=None, right=False):
        font = font or tr("Song", "Helvetica")
        canvas.setFont(font, size)
        canvas.setFillColor(HexColor(colour))
        length = pdfmetrics.stringWidth(text, font, size)
        if right:
            x -= length
        assert x >= 39 and x + length <= W - 39, (text,length)
        canvas.drawString(x, y, text)
    def rule(y, col=light):
        canvas.setLineWidth(.8)
        canvas.setStrokeColor(HexColor(col))
        canvas.line(52, y, W-52, y)
    put(52, 786, "zslcz    /    RESEARCH PAPERS", 10, teal, "Helvetica-Bold")
    put(W-52, 786, tr("中文版    ·    2026 年 12 月 18 日", "ENGLISH    /    18 DECEMBER 2026"), 10, muted, right=True)
    rule(772,teal)
    title = tr("酉随机矩阵的星形性", "Star-shapedness of unistochastic sets")
    put(52, 691, tr(title,"Star-shapedness of"), tr(31,36), navy, tr("Hei","Times-Bold"))
    put(52, 646, tr("四阶证明与高阶反例","unistochastic sets"), tr(25,36), teal, tr("Song","Times-Bold"))
    # Two regular polygons refer to the marked sets of five and nine indices.
    for k, x, y, r in [(9,478,669,47),(5,478,669,23)]:
        pts=[(x+r*sin(2*pi*i/k),y+r*cos(2*pi*i/k)) for i in range(k)]
        canvas.setStrokeColor(HexColor("#97BDB6" if k==9 else teal))
        canvas.setLineWidth(1)
        for i,pt in enumerate(pts):
            canvas.line(*pt,*pts[(i+1)%k])
        for pt in pts:
            canvas.setFillColor(HexColor(teal if k==9 else navy))
            canvas.circle(*pt,2.8,stroke=0,fill=1)
    put(52, 574, tr("向一张量子转移概率表中逐步加入均匀噪声，何时仍能用一个酉矩阵实现？",
                   "When does adding uniform noise preserve a unitary realization?"), tr(12,14), navy, tr("Song","Times-Italic"))
    put(52, 544, tr("四阶的整条线段都可行。五阶起，每个阶数都存在不可行的中间点。",
                   "Every such segment remains feasible in order four. Gaps occur in every order from five on."), tr(11,11), muted)
    one = tr("四阶酉随机矩阵集合的星形性","The order-four theorem")
    two = tr("五阶及以上酉随机矩阵的星形反例","Counterexamples in orders five and above")
    for j, (y, heading, page, info, extra) in enumerate([
        (476, one, 2, tr("最近点、两组 Gram 矩阵及边界割线","Nearest points, simultaneous Gram realization and boundary secants"),
         tr("附混合与局部几何推论","With consequences for mixing and local geometry")),
        (341, two, count+2, tr("五阶相位矛盾、全阶升阶估计及九阶循环反例","Five-index obstruction and the cyclic construction in order nine"),
         tr("附星心限制、乘积障碍与后续分析","With star centres, products and further analysis"))]):
        rule(y+22)
        put(52, y-14, ["I","II"][j], 16, teal, "Times-Bold")
        put(92, y-14, heading, tr(15,17), navy,tr("Hei","Times-Bold"))
        put(W-52, y-14, tr("第 %d 页"%page, "p. %d"%page), 11, teal, right=True)
        put(92, y-46, info, 11, muted)
        put(92, y-67, extra, 11, muted)
    rule(228)
    put(52, 191, tr("复核说明","VERIFICATION"), 10, teal, tr("Hei","Helvetica-Bold"))
    put(52, 166, tr("两篇论文保留各自的页码和公式编号。点击上方篇名或使用书签跳转。",
                    "The papers retain their own pagination. Select a title above or use the bookmarks."),10, muted)
    put(52, 146, tr("主要定理含 Lean 4 证明。形式化范围及精确数据见仓库内的复核说明。",
                    "The repository lists the Lean 4 statements, their scope and the exact example data."),10, muted)
    put(52, 79, "github.com/zslcz/four-state-unistochasticity", 10, teal, "Helvetica")
    put(W-52, 79, tr("预印本合集","PREPRINTS"),10,muted,right=True)
    canvas.linkURL(URL,(52,71,270,92),relative=0)
    canvas.showPage()
    canvas.save()
    out.seek(0)
    writer = PdfWriter()
    writer.add_page(PdfReader(out).pages[0])
    writer.append(paper, outline_item=one)
    # The sequel contains no internal annotation links. Import its bookmarks
    # by page to keep its equation names separate from those of the first paper.
    for page in sequel.pages:
        writer.add_page(page)
    second = writer.add_outline_item(two,count+1)
    for item in sequel.outline[1]:
        index=sequel.get_destination_page_number(item)
        writer.add_outline_item(item.title,count+1+index,parent=second)
    for y,page in [(476,1),(341,count+1)]:
        writer.add_annotation(0,Link(rect=(51,y-90,W-51,y+19),target_page_index=page))
    writer.set_page_label(0,0,prefix=tr("目录","Contents"))
    writer.set_page_label(1,count,style=PageLabelStyle.DECIMAL,prefix="I-",start=1)
    writer.set_page_label(count+1,n-1,style=PageLabelStyle.DECIMAL,prefix="II-",start=1)
    writer.add_metadata({"/Title":title,"/Author":"zslcz"})
    path = ROOT / ("unistochastic-" + lang + ".pdf")
    writer.write(path)
    final = PdfReader(path)
    assert len(final.pages)==n
    assert all(len(p.extract_text()) > 100 for p in final.pages)
    assert len(final.pages[0].get("/Annots"))==3
    assert final.page_labels[-1]=="II-9"
    print(path.name, n, "pages")
if __name__ == "__main__":
    for language in ("zh","en"):
        assemble(language)
