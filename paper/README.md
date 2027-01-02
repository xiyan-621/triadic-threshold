# Manuscripts

| Paper | English | 中文 |
| --- | --- | --- |
| I · Threshold | [PDF](threshold.pdf) · [Typst](main.typ) | [PDF](threshold-zh.pdf) · [Typst](zh.typ) |
| II · Window | [PDF](window.pdf) · [Typst](window.typ) | [PDF](window-zh.pdf) · [Typst](window-zh.typ) |

## Paper III

| Language | Manuscript | Standalone source |
| --- | --- | --- |
| English | [The sharp window and a second-order shift for two-page book closure](sharp-window.pdf) | [sharp-window.tex](sharp-window.tex) |
| 中文 | [双页书图闭包的精确窗口与二阶位移](sharp-window-zh.pdf) | [sharp-window-zh.tex](sharp-window-zh.tex) |

## Paper IV

| Language | Manuscript | Standalone source |
| --- | --- | --- |
| English | [The Gaussian profile and the limiting width of two-page book closure](gaussian-window.pdf) | [gaussian-window.tex](gaussian-window.tex) |
| 中文 | [双页书图闭包的高斯极限与临界窗口宽度常数](gaussian-window-zh.pdf) | [gaussian-window-zh.tex](gaussian-window-zh.tex) |

Paper IV establishes the limiting profile, the quantile expansion and the limiting width left open by Paper III. The fourth paper uses the estimates of the preceding papers. The [proof guide](../Triadic/README.md#paper-iv) links each step to Lean.

## Building Papers III and IV

These manuscripts follow the single-file AMS article format of the [Fejes–Tóth manuscript](https://github.com/HABAI182/fejes-toth-r3/blob/master/paper/fejes_toth_r3.tex). Each file contains its table, references and proof guide. Each file can be compiled on its own. No external figure, bibliography file, simulation archive or Lean build is required for typesetting.

Run from the repository root with Tectonic (tested with 0.17.0).

```sh
tectonic paper/sharp-window.tex
tectonic paper/sharp-window-zh.tex
tectonic paper/gaussian-window.tex
tectonic paper/gaussian-window-zh.tex
```

For a traditional TeX installation, use XeLaTeX with the packages listed in each source. Run twice or until cross-references stabilize. The Chinese source uses xeCJK and selects the Windows SimSun family, Noto Serif CJK SC or Fandol. Pagination can vary by font. The checked PDFs used the Windows fonts. For Paper IV [check_limit.py](../checks/check_limit.py) verifies the bounds with rational arithmetic. For Paper III the [table and algebra check](../checks/check_paper.py) uses the archived samples and only Python's standard library.

## Papers I and II

Run from the repository root. These earlier PDFs were built with Typst 0.15.1, Libertinus Serif and Noto Serif SC for Chinese.

```sh
typst compile --root . paper/main.typ paper/threshold.pdf
typst compile --root . paper/zh.typ paper/threshold-zh.pdf
typst compile --root . paper/window.typ paper/window.pdf
typst compile --root . paper/window-zh.typ paper/window-zh.pdf
```

Both versions of Paper II use [figures.typ](figures.typ). Its second figure reads the [finite table](../checks/finite.csv). Keep the repository root accessible to Typst. The [proof guide](../Triadic/README.md) links the arguments to Lean.
