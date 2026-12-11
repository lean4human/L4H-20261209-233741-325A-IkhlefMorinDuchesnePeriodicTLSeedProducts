-- trureturing-ref: 2882afff00aba75d4fbf75339d3ca237942c4588
import Mathlib
import Target
import D5.S3.Quantum.Algebra.PeriodicTemperleyLiebSeedProduct

/-!
trureturing proves `result : claim` in `D5.S3.Quantum.Algebra.PeriodicTemperleyLiebSeedProduct` at the
pinned commit: the seed recursions (C.5) and (C.26) evaluate to the closed product at `y = εq^m`.
The upstream `qbr`, `qcb`, `al`, `seedX`, `seedSigma` and `seedProduct` have the same equations as
the topic's `imdQInteger`, `imdQSum`, `imdAlpha`, `imdSeedX`, `imdSeedSigma` and `imdSeedProduct`.
The two-step recursions are identified by induction on the index, carrying two consecutive terms,
through their equation lemmas; then the topic's proposition is the upstream `claim`.
-/

theorem IkhlefBridge.qint_eq :
    imdQInteger = D5.S3.Quantum.Algebra.PeriodicTemperleyLiebSeedProduct.qbr := rfl

theorem IkhlefBridge.qsum_eq :
    imdQSum = D5.S3.Quantum.Algebra.PeriodicTemperleyLiebSeedProduct.qcb := rfl

theorem IkhlefBridge.alpha_eq :
    imdAlpha = D5.S3.Quantum.Algebra.PeriodicTemperleyLiebSeedProduct.al := rfl

theorem IkhlefBridge.product_eq :
    imdSeedProduct = D5.S3.Quantum.Algebra.PeriodicTemperleyLiebSeedProduct.seedProduct := by
  first
  | rfl
  | (funext q x w ε N
     unfold imdSeedProduct D5.S3.Quantum.Algebra.PeriodicTemperleyLiebSeedProduct.seedProduct
     congr!)

theorem IkhlefBridge.seedX_pair (q x y w : ℂ) (p : ℕ) (n : ℕ) :
    imdSeedX q x y w p n = D5.S3.Quantum.Algebra.PeriodicTemperleyLiebSeedProduct.seedX q x y w p n ∧
      imdSeedX q x y w p (n + 1) =
        D5.S3.Quantum.Algebra.PeriodicTemperleyLiebSeedProduct.seedX q x y w p (n + 1) := by
  induction n with
  | zero =>
    constructor
    · simp only [imdSeedX, D5.S3.Quantum.Algebra.PeriodicTemperleyLiebSeedProduct.seedX]
    · simp only [imdSeedX, D5.S3.Quantum.Algebra.PeriodicTemperleyLiebSeedProduct.seedX,
        IkhlefBridge.qsum_eq, IkhlefBridge.alpha_eq]
      try rfl
  | succ n ih =>
    refine ⟨ih.2, ?_⟩
    show imdSeedX q x y w p (n + 2) =
      D5.S3.Quantum.Algebra.PeriodicTemperleyLiebSeedProduct.seedX q x y w p (n + 2)
    simp only [imdSeedX, D5.S3.Quantum.Algebra.PeriodicTemperleyLiebSeedProduct.seedX, ih.1, ih.2,
      IkhlefBridge.qint_eq, IkhlefBridge.qsum_eq, IkhlefBridge.alpha_eq]
    try rfl

theorem IkhlefBridge.seedSigma_pair (q x y w : ℂ) (n : ℕ) :
    imdSeedSigma q x y w n =
        D5.S3.Quantum.Algebra.PeriodicTemperleyLiebSeedProduct.seedSigma q x y w n ∧
      imdSeedSigma q x y w (n + 1) =
        D5.S3.Quantum.Algebra.PeriodicTemperleyLiebSeedProduct.seedSigma q x y w (n + 1) := by
  induction n with
  | zero =>
    constructor
    · simp only [imdSeedSigma, D5.S3.Quantum.Algebra.PeriodicTemperleyLiebSeedProduct.seedSigma]
    · simp only [imdSeedSigma, D5.S3.Quantum.Algebra.PeriodicTemperleyLiebSeedProduct.seedSigma,
        IkhlefBridge.qsum_eq, IkhlefBridge.alpha_eq]
      try rfl
  | succ n ih =>
    refine ⟨ih.2, ?_⟩
    show imdSeedSigma q x y w (n + 2) =
      D5.S3.Quantum.Algebra.PeriodicTemperleyLiebSeedProduct.seedSigma q x y w (n + 2)
    simp only [imdSeedSigma, D5.S3.Quantum.Algebra.PeriodicTemperleyLiebSeedProduct.seedSigma, ih.1,
      ih.2, IkhlefBridge.qint_eq, IkhlefBridge.qsum_eq, IkhlefBridge.alpha_eq]
    try rfl

theorem wishpool_solution : wishpool_target_prop := by
  intro q x w ε hq hx hw hroot hε
  obtain ⟨hX, hS⟩ :=
    D5.S3.Quantum.Algebra.PeriodicTemperleyLiebSeedProduct.result q x w ε hq hx hw hroot hε
  refine ⟨fun p m hp hpm => ?_, fun m => ?_⟩
  · rw [(IkhlefBridge.seedX_pair q x (ε * q ^ m) w p (m - p)).1, IkhlefBridge.product_eq]
    exact hX p m hp hpm
  · rw [(IkhlefBridge.seedSigma_pair q x (ε * q ^ m) w m).1, IkhlefBridge.product_eq]
    exact hS m
