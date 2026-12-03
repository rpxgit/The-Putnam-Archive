# 🏆 The Putnam Archive

[![License: MIT](https://img.shields.io/badge/License-MIT-blue.svg)](LICENSE)

An unofficial, structured archive of the **William Lowell Putnam Mathematical Competition** papers spanning **1985–2025**, organized in LaTeX (`.tex`) and compiled PDF (`.pdf`) formats.

---

## 🗺️ Archive Overview

The repository separates older problem-only papers from complete problem-and-solution sets to prevent spoilers and keep files organized chronologically by year:

* **1995 – Present (1995–2025):** Complete sets with `.tex` and `.pdf` files for both Exam Problems (`YYYY`) and Solutions (`YYYYs`) — 31 years (62 `.tex` and 62 `.pdf` files).
* **1985 – 1994:** Exam Problems only in `.tex` and `.pdf` formats — 10 years (10 `.tex` and 10 `.pdf` files). Solutions are not included for this range.

### 📊 Format Availability Matrix

| Timeline | Problems (`.tex`) | Problems (`.pdf`) | Solutions (`.tex`) | Solutions (`.pdf`) | Coverage |
| :--- | :---: | :---: | :---: | :---: | :--- |
| **1995 – 2025** | ✅ Yes | ✅ Yes | ✅ Yes | ✅ Yes | Full Problems + Solutions |
| **1985 – 1994** | ✅ Yes | ✅ Yes | ❌ *N/A* | ❌ *N/A* | Exam Statements Only |

---

## 📁 Directory Structure

```text
├── Problems without Solutions (1985-1994)/   # Exam sheets only (1985–1994)
│   ├── PDF/
│   │   ├── 1985.pdf
│   │   └── ... (through 1994.pdf)
│   └── TeX/
│       ├── 1985.tex
│       └── ... (through 1994.tex)
│
├── Problems & Solutions (1995-Present)/      # Exam sheets + solutions (1995–2025)
│   ├── PDF/
│   │   ├── 1995.pdf
│   │   ├── 1995s.pdf
│   │   └── ... (through 2025.pdf, 2025s.pdf)
│   └── TeX/
│       ├── 1995.tex
│       ├── 1995s.tex
│       └── ... (through 2025.tex, 2025s.tex)
│
├── LICENSE
└── README.md
```

### 📝 Naming Convention
* `YYYY.tex` / `YYYY.pdf` — Problem statements for year `YYYY`.
* `YYYYs.tex` / `YYYYs.pdf` — Solutions for year `YYYY` (`1995` onward, denoted by the `s` suffix).

---

## 🛠️ Compiling `.tex` Files

To compile the source `.tex` documents locally, install a standard LaTeX distribution (such as TeX Live, MiKTeX, or MacTeX) with `revtex4-1` and standard math/formatting packages (`amsmath`, `mathptmx`, plus `amsthm`, `hyperref`, `tikz`, and `multirow` in newer files).

Run `pdflatex` in the target `TeX/` directory on any year or solution file:

```bash
pdflatex 1995.tex
pdflatex 1995s.tex
```

---

## ⚖️ Copyright, Attributions & License

* **Problems:** The exam questions are copyrighted by the **Mathematical Association of America (MAA)** and are included here for educational, archival, and non-commercial study purposes.
* **Solutions:** The solution documents from 1995 onward were compiled through collaborative efforts by **Manjul Bhargava, Kiran Kedlaya, and Lenhard (Lenny) Ng** (with year-specific authorship noted in each `.tex` header).
* **Repository License:** See [LICENSE](LICENSE) (MIT License).
