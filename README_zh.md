# 顶点度量体积柔性：双反例否定 CJT 猜想 22 与 LNPR Hall 型猜想 4.1–4.2（Lean 4）

[![Lean 4.36.0](https://img.shields.io/badge/Lean-4.36.0-blue.svg)](https://github.com/leanprover/lean4/releases/tag/v4.36.0)
[![Axioms](https://img.shields.io/badge/Axioms-propext%20%7C%20Classical.choice%20%7C%20Quot.sound-brightgreen.svg)](#核验摘要与-ai-贡献声明)
[![Pure Mathlib](https://img.shields.io/badge/Dependencies-Pure%20Mathlib-informational.svg)](#核验摘要与-ai-贡献声明)
[![License](https://img.shields.io/badge/License-Apache--2.0-lightgrey.svg)](LICENSE)

> [English README](README.md) · [英文论文 PDF (5 页)](paper/volume_rigidity_flex_paper.pdf) · [独立核验指南](verify/AGENT_VERIFY_GUIDE.md)

本项目使用 **Lean 4.36.0 + 纯 Mathlib** 无条件形式化并用统一的归一化逆顶点度量机制**一举否定两篇顶刊体积刚性猜想**：(1) **Cruickshank–Jackson–Tanigawa (*Combinatorica* 46, 2026) 猜想 22** 在每个维度 $d \ge 7$ 均不成立，给出显式 $(d-3)(d-6)/2$ 维光滑保体积非全等形变（`VR.apex_metric_flex`、`VR.cjt_conjecture_22`）；(2) **Lew–Nevo–Peled–Raz (*Forum Math. Sigma* 13:e195, 2025) Hall 型猜想 4.1 与 4.2** 在 $(k,d)=(6,8)$ 的 11 顶点八面体锥上不成立——普通刚性秩与面-边关联匹配均为 $52$，而泛型体积刚性秩恰为 $47$（`VR.lnpr_conjectures_4_1_and_4_2`）。（不反驳闭流形体积刚性猜想。）

---

## 核心形式化入口

- **3 条顶层原生定理**（`VR`）：`VR.apex_metric_flex`、`VR.cjt_conjecture_22`、`VR.lnpr_conjectures_4_1_and_4_2`。

---

## 零依赖离线内核复验（无需安装 Mathlib / Lake）

从 **GitHub Release (`v1.0.0`)** 下载无二进制跨平台内核包 `VolumeRigidityFlex-4.36.0-kernel.zip`（41.85 MB），解压后使用官方 **Lean 4.36.0** 与 Python 3.10+ 运行：

```bash
python -I -B verify/replay.py --bin /path/to/lean-4.36.0/bin
```

预期核验输出（退出码 `0`）：
- `SHA-256 091e6b45a4ea212b69c7eca8965a21ebdc02c77378529f5597217d3019e947b4`（`volume-rigidity-flex.jsonl`，269,511,403 字节，30,493 条定理）
- 公理严格限定为 `{Classical.choice, Quot.sound, propext}`
- `Lean default kernel accepts the solution` · `leanchecker exit 0`

---

## 核验摘要与 AI 贡献声明

- **证明语料规模**：34 个纯 Mathlib Lean 4.36.0 模块，零 `sorry`、零自定义公理。
- **AI 贡献声明**：本研究通过人机协作完成。核心数学证明与纯 Mathlib 的 Lean 4 形式化工作**主要由 AI 系统完成**（GPT-6.3-Astra，经由 Dots 与 Codex）；**Gemini 4 Neon**（经由 Antigravity）协助完成独立审计、无二进制跨平台验算包封装、论文排版、双语说明与仓库整理。人类作者负责选题定向、工作流编排、独立复核及学术规范把关，并对公开发布的全部内容负责。
