module

public import Mathlib.AlgebraicTopology.FundamentalGroupoid.SimplyConnected
public import Mathlib.Analysis.SpecialFunctions.Gamma.Basic
public import Mathlib.Geometry.Manifold.Riemannian.Basic
public import Mathlib.Geometry.Manifold.VectorBundle.CovariantDerivative.Metric
public import Mathlib.Geometry.Manifold.VectorBundle.CovariantDerivative.Torsion
public import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
public import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace

@[expose] public section

namespace Mathoverflow314701

open MeasureTheory Bundle Filter Set Manifold Function

open scoped Manifold ContDiff Bundle Topology ENNReal

def IsSmoothVectorField (n : ℕ) {M : Type*} [TopologicalSpace M]
    [ChartedSpace (EuclideanSpace ℝ (Fin n)) M] [IsManifold (𝓡 n) ∞ M]
    (X : (x : M) → TangentSpace (𝓡 n) x) : Prop :=
  ContMDiff (𝓡 n) ((𝓡 n).prod 𝓘(ℝ, EuclideanSpace ℝ (Fin n))) ∞
    (fun x : M => (X x : TangentBundle (𝓡 n) M))

noncomputable def riemannCurvature (n : ℕ) {M : Type*} [TopologicalSpace M]
    [ChartedSpace (EuclideanSpace ℝ (Fin n)) M] [IsManifold (𝓡 n) ∞ M]
    (cov : CovariantDerivative (𝓡 n) (EuclideanSpace ℝ (Fin n))
      (TangentSpace (𝓡 n) : M → Type _))
    (X Y Z : (x : M) → TangentSpace (𝓡 n) x) (x : M) : TangentSpace (𝓡 n) x :=
  cov (fun y : M => cov Z y (Y y)) x (X x) - cov (fun y : M => cov Z y (X y)) x (Y x) -
    cov Z x (VectorField.mlieBracket (𝓡 n) X Y x)

def IsLeviCivitaConnection (n : ℕ) {M : Type*} [TopologicalSpace M]
    [ChartedSpace (EuclideanSpace ℝ (Fin n)) M] [IsManifold (𝓡 n) ∞ M]
    [RiemannianBundle (TangentSpace (𝓡 n) : M → Type _)]
    [IsContMDiffRiemannianBundle (𝓡 n) ∞ (EuclideanSpace ℝ (Fin n))
      (TangentSpace (𝓡 n) : M → Type _)]
    (cov : CovariantDerivative (𝓡 n) (EuclideanSpace ℝ (Fin n))
      (TangentSpace (𝓡 n) : M → Type _)) : Prop :=
  let _ : IsContMDiffRiemannianBundle (𝓡 n) 1 (EuclideanSpace ℝ (Fin n))
      (TangentSpace (𝓡 n) : M → Type _) :=
    IsContMDiffRiemannianBundle.of_le (n := ∞) (WithTop.coe_le_coe.mpr le_top)
  cov.IsMetricCompatible ∧ cov.torsion = 0

def IsSmoothOrthonormalFrameAt (n : ℕ) {M : Type*} [TopologicalSpace M]
    [ChartedSpace (EuclideanSpace ℝ (Fin n)) M] [IsManifold (𝓡 n) ∞ M]
    [RiemannianBundle (TangentSpace (𝓡 n) : M → Type _)]
    (x : M) (E : Fin n → (y : M) → TangentSpace (𝓡 n) y) : Prop :=
  (∀ i : Fin n, IsSmoothVectorField n (E i)) ∧
    ∀ i j : Fin n, @inner ℝ (TangentSpace (𝓡 n) x) _ (E i x) (E j x) = if i = j then 1 else 0

noncomputable def ricciQuadratic (n : ℕ) {M : Type*} [TopologicalSpace M]
    [ChartedSpace (EuclideanSpace ℝ (Fin n)) M] [IsManifold (𝓡 n) ∞ M]
    [RiemannianBundle (TangentSpace (𝓡 n) : M → Type _)]
    (cov : CovariantDerivative (𝓡 n) (EuclideanSpace ℝ (Fin n))
      (TangentSpace (𝓡 n) : M → Type _))
    (E : Fin n → (y : M) → TangentSpace (𝓡 n) y)
    (V : (y : M) → TangentSpace (𝓡 n) y) (x : M) : ℝ :=
  ∑ i : Fin n, @inner ℝ (TangentSpace (𝓡 n) x) _ (riemannCurvature n cov (E i) V V x) (E i x)

noncomputable def scalarCurvatureAt (n : ℕ) {M : Type*} [TopologicalSpace M]
    [ChartedSpace (EuclideanSpace ℝ (Fin n)) M] [IsManifold (𝓡 n) ∞ M]
    [RiemannianBundle (TangentSpace (𝓡 n) : M → Type _)]
    (cov : CovariantDerivative (𝓡 n) (EuclideanSpace ℝ (Fin n))
      (TangentSpace (𝓡 n) : M → Type _))
    (E : Fin n → (y : M) → TangentSpace (𝓡 n) y) (x : M) : ℝ :=
  ∑ j : Fin n, ricciQuadratic n cov E (E j) x

def HasCurvatureRegime (n : ℕ) (M : Type*) [TopologicalSpace M]
    [ChartedSpace (EuclideanSpace ℝ (Fin n)) M] [IsManifold (𝓡 n) ∞ M]
    [RiemannianBundle (TangentSpace (𝓡 n) : M → Type _)]
    [IsContMDiffRiemannianBundle (𝓡 n) ∞ (EuclideanSpace ℝ (Fin n))
      (TangentSpace (𝓡 n) : M → Type _)] (r_lo r_hi s₀ : ℝ) : Prop :=
  ∃ cov : CovariantDerivative (𝓡 n) (EuclideanSpace ℝ (Fin n)) (TangentSpace (𝓡 n) : M → Type _),
    IsLeviCivitaConnection n cov ∧
    (∀ (X Y : (y : M) → TangentSpace (𝓡 n) y),
      IsSmoothVectorField n X → IsSmoothVectorField n Y → ∀ x : M,
        0 ≤ @inner ℝ (TangentSpace (𝓡 n) x) _ (riemannCurvature n cov X Y Y x) (X x)) ∧
    ∀ (x : M) (E : Fin n → (y : M) → TangentSpace (𝓡 n) y), IsSmoothOrthonormalFrameAt n x E →
      (∀ V : (y : M) → TangentSpace (𝓡 n) y, IsSmoothVectorField n V →
        r_lo * ‖V x‖ ^ 2 ≤ ricciQuadratic n cov E V x ∧
          ricciQuadratic n cov E V x ≤ r_hi * ‖V x‖ ^ 2) ∧ s₀ ≤ scalarCurvatureAt n cov E x

def HasNonnegRicciAndScalarAtLeast (n : ℕ) (M : Type*) [TopologicalSpace M]
    [ChartedSpace (EuclideanSpace ℝ (Fin n)) M] [IsManifold (𝓡 n) ∞ M]
    [RiemannianBundle (TangentSpace (𝓡 n) : M → Type _)]
    [IsContMDiffRiemannianBundle (𝓡 n) ∞ (EuclideanSpace ℝ (Fin n))
      (TangentSpace (𝓡 n) : M → Type _)] (s₀ : ℝ) : Prop :=
  ∃ cov : CovariantDerivative (𝓡 n) (EuclideanSpace ℝ (Fin n)) (TangentSpace (𝓡 n) : M → Type _),
    IsLeviCivitaConnection n cov ∧
    ∀ (x : M) (E : Fin n → (y : M) → TangentSpace (𝓡 n) y), IsSmoothOrthonormalFrameAt n x E →
      (∀ V : (y : M) → TangentSpace (𝓡 n) y, IsSmoothVectorField n V →
        0 ≤ ricciQuadratic n cov E V x) ∧ s₀ ≤ scalarCurvatureAt n cov E x

def IsRiemannianVolume (n : ℕ) (M : Type*) [TopologicalSpace M]
    [ChartedSpace (EuclideanSpace ℝ (Fin n)) M]
    [RiemannianBundle (TangentSpace (𝓡 n) : M → Type _)]
    [MeasurableSpace M] (μ : Measure M) : Prop :=
  ∀ e ∈ atlas (EuclideanSpace ℝ (Fin n)) M, ∀ s : Set M, MeasurableSet s → s ⊆ e.source →
    μ s = ∫⁻ y in e '' s, ENNReal.ofReal (Real.sqrt ((Matrix.of fun i j : Fin n =>
      @inner ℝ (TangentSpace (𝓡 n) (e.symm y)) _
        (mfderiv (𝓡 n) (𝓡 n) e.symm y (EuclideanSpace.single i 1))
        (mfderiv (𝓡 n) (𝓡 n) e.symm y (EuclideanSpace.single j 1))).det))

noncomputable def unitSphereVolume (n : ℕ) : ℝ :=
  2 * Real.pi ^ (((n : ℝ) + 1) / 2) / Real.Gamma (((n : ℝ) + 1) / 2)

noncomputable def unitBallVolume (n : ℕ) : ℝ :=
  Real.pi ^ ((n : ℝ) / 2) / Real.Gamma ((n : ℝ) / 2 + 1)

lemma hasNonnegRicciAndScalar_of_regime {n : ℕ} {M : Type*} [TopologicalSpace M]
    [ChartedSpace (EuclideanSpace ℝ (Fin n)) M] [IsManifold (𝓡 n) ∞ M]
    [RiemannianBundle (TangentSpace (𝓡 n) : M → Type _)]
    [IsContMDiffRiemannianBundle (𝓡 n) ∞ (EuclideanSpace ℝ (Fin n))
      (TangentSpace (𝓡 n) : M → Type _)]
    {r_lo r_hi s₀ s₁ : ℝ} (hr : 0 ≤ r_lo) (hs : s₁ ≤ s₀)
    (h : HasCurvatureRegime n M r_lo r_hi s₀) : HasNonnegRicciAndScalarAtLeast n M s₁ := by
  sorry

theorem exists_smoothFrame_and_extension (n : ℕ) {M : Type*} [TopologicalSpace M] [T2Space M]
    [ChartedSpace (EuclideanSpace ℝ (Fin n)) M] [IsManifold (𝓡 n) ∞ M]
    [RiemannianBundle (TangentSpace (𝓡 n) : M → Type _)] (x : M) :
    (∀ v : TangentSpace (𝓡 n) x, ∃ V : (y : M) → TangentSpace (𝓡 n) y,
      IsSmoothVectorField n V ∧ V x = v) ∧
    ∃ E : Fin n → (y : M) → TangentSpace (𝓡 n) y, IsSmoothOrthonormalFrameAt n x E := by
  sorry

lemma unitSphereVolume_pos (n : ℕ) : 0 < unitSphereVolume n := by
  sorry

lemma unitBallVolume_pos (n : ℕ) : 0 < unitBallVolume n := by
  sorry

lemma unitSphereVolume_add_two (n : ℕ) :
    unitSphereVolume (n + 2) = 2 * Real.pi / ((n : ℝ) + 1) * unitSphereVolume n := by
  sorry

lemma unitSphereVolume_two : unitSphereVolume 2 = 4 * Real.pi := by
  sorry

lemma unitSphereVolume_three : unitSphereVolume 3 = 2 * Real.pi ^ 2 := by
  sorry

lemma unitSphereVolume_four : unitSphereVolume 4 = 8 / 3 * Real.pi ^ 2 := by
  sorry

lemma unitSphereVolume_five : unitSphereVolume 5 = Real.pi ^ 3 := by
  sorry

lemma unitSphereVolume_six : unitSphereVolume 6 = 16 / 15 * Real.pi ^ 3 := by
  sorry

lemma unitBallVolume_add_two (n : ℕ) :
    unitBallVolume (n + 2) = 2 * Real.pi / ((n : ℝ) + 2) * unitBallVolume n := by
  sorry

lemma euclidean_volume_closedBall_eq (k : ℕ) (hk : 1 ≤ k) (x : EuclideanSpace ℝ (Fin k))
    {R : ℝ} (hR : 0 ≤ R) :
    volume (Metric.closedBall x R) = ENNReal.ofReal (unitBallVolume k * R ^ k) := by
  sorry

theorem log_Gamma_half_bounds (m : ℕ) (hm : 1 ≤ m) :
    Real.log (2 * Real.pi) / 2 + ((m : ℝ) / 2 - 1 / 2) * Real.log ((m : ℝ) / 2) - (m : ℝ) / 2 ≤
      Real.log (Real.Gamma ((m : ℝ) / 2)) ∧
    Real.log (Real.Gamma ((m : ℝ) / 2)) ≤
      Real.log (2 * Real.pi) / 2 + ((m : ℝ) / 2 - 1 / 2) * Real.log ((m : ℝ) / 2) -
        (m : ℝ) / 2 + 1 / (6 * (m : ℝ)) := by
  sorry

theorem surface_scalar_eq_two_gauss {M : Type*} [TopologicalSpace M]
    [ChartedSpace (EuclideanSpace ℝ (Fin 2)) M] [IsManifold (𝓡 2) ∞ M]
    [RiemannianBundle (TangentSpace (𝓡 2) : M → Type _)]
    (cov : CovariantDerivative (𝓡 2) (EuclideanSpace ℝ (Fin 2))
      (TangentSpace (𝓡 2) : M → Type _))
    (hskew : ∀ (X : (y : M) → TangentSpace (𝓡 2) y), IsSmoothVectorField 2 X → ∀ y : M,
      @inner ℝ (TangentSpace (𝓡 2) y) _ (riemannCurvature 2 cov X X X y) (X y) = 0)
    (hsym : ∀ (X Y : (y : M) → TangentSpace (𝓡 2) y),
      IsSmoothVectorField 2 X → IsSmoothVectorField 2 Y → ∀ y : M,
      @inner ℝ (TangentSpace (𝓡 2) y) _ (riemannCurvature 2 cov X Y Y y) (X y) =
        @inner ℝ (TangentSpace (𝓡 2) y) _ (riemannCurvature 2 cov Y X X y) (Y y))
    (x : M) (E : Fin 2 → (y : M) → TangentSpace (𝓡 2) y) (hE : IsSmoothOrthonormalFrameAt 2 x E) :
    scalarCurvatureAt 2 cov E x =
      2 * @inner ℝ (TangentSpace (𝓡 2) x) _
        (riemannCurvature 2 cov (E 0) (E 1) (E 1) x) (E 0 x) ∧
    (2 ≤ scalarCurvatureAt 2 cov E x ↔
      1 ≤ @inner ℝ (TangentSpace (𝓡 2) x) _
        (riemannCurvature 2 cov (E 0) (E 1) (E 1) x) (E 0 x)) := by
  sorry

theorem low_dimension_volume_impossibility :
    (∀ {M : Type*} [MetricSpace M] [CompactSpace M] [MeasurableSpace M] (μ : Measure M)
      (γ : ℝ → M) {d : ℝ}, 0 ≤ d → Metric.diam (univ : Set M) ≤ d →
      (∃ x₀ : M, γ 0 = x₀ ∧ ∀ y : M, ∃ s : ℝ, |s| ≤ dist x₀ y ∧ γ s = y) →
      (∀ a b : ℝ, a ≤ b → μ (γ '' Icc a b) ≤ ENNReal.ofReal (b - a)) →
      (μ univ).toReal ≤ 2 * d ∧ (d ≤ Real.pi → (μ univ).toReal ≤ unitSphereVolume 1)) ∧
    (∀ (j j' K : ℝ → ℝ) {r : ℝ}, 0 ≤ r → j 0 = 0 → j' 0 = 1 →
      (∀ t ∈ Icc 0 r, HasDerivAt j (j' t) t) →
      (∀ t ∈ Icc 0 r, HasDerivAt j' (-K t * j t) t) →
      (∀ t ∈ Ioo 0 r, 0 < j t) → (∀ t ∈ Icc 0 r, 1 ≤ K t) →
      r ≤ Real.pi ∧ (∀ t ∈ Icc 0 r, j t ≤ Real.sin t) ∧
      2 * Real.pi * (∫ t in (0 : ℝ)..r, j t) ≤ unitSphereVolume 2) := by
  sorry

lemma posDef_isVonNBounded {n : ℕ}
    {A : EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin n) →L[ℝ] ℝ}
    (hpos : ∀ v, v ≠ 0 → 0 < A v v) :
    Bornology.IsVonNBounded ℝ {v : EuclideanSpace ℝ (Fin n) | A v v < 1} := by
  sorry

structure RoundSphere (m : ℕ) (r : ℝ) where
  /-- Ambient Euclidean coordinate vector in `ℝ^{m + 1}`. -/
  val : EuclideanSpace ℝ (Fin (m + 1))
  /-- Defining sphere equation `‖val‖ = r`. -/
  norm_val : ‖val‖ = r

lemma sphere_ext {m : ℕ} {r : ℝ} {p q : RoundSphere m r} (h : p.val = q.val) : p = q := by
  sorry

instance instTopologicalSpaceRoundSphere (m : ℕ) (r : ℝ) :
    TopologicalSpace (RoundSphere m r) :=
  TopologicalSpace.induced RoundSphere.val inferInstance

lemma isEmbedding_roundSphere_val (m : ℕ) (r : ℝ) :
    Topology.IsEmbedding (RoundSphere.val : RoundSphere m r → EuclideanSpace ℝ (Fin (m + 1))) := by
  sorry

lemma roundSphere_isCompact (m : ℕ) (r : ℝ) : IsCompact (univ : Set (RoundSphere m r)) := by
  sorry

instance instCompactSpaceRoundSphere (m : ℕ) (r : ℝ) : CompactSpace (RoundSphere m r) :=
  ⟨roundSphere_isCompact m r⟩

instance instT2SpaceRoundSphere (m : ℕ) (r : ℝ) : T2Space (RoundSphere m r) :=
  (isEmbedding_roundSphere_val m r).t2Space

instance instSecondCountableRoundSphere (m : ℕ) (r : ℝ) :
    SecondCountableTopology (RoundSphere m r) :=
  (isEmbedding_roundSphere_val m r).secondCountableTopology

instance instMeasurableSpaceRoundSphere (m : ℕ) (r : ℝ) :
    MeasurableSpace (RoundSphere m r) :=
  borel (RoundSphere m r)

instance instBorelSpaceRoundSphere (m : ℕ) (r : ℝ) : BorelSpace (RoundSphere m r) := ⟨rfl⟩

def poleFlipFun (m : ℕ) (x : EuclideanSpace ℝ (Fin (m + 1))) :
    EuclideanSpace ℝ (Fin (m + 1)) :=
  WithLp.toLp 2 (Fin.cases (-x.ofLp 0) fun i => x.ofLp i.succ)

lemma poleFlip_map_add (m : ℕ) (x y : EuclideanSpace ℝ (Fin (m + 1))) :
    poleFlipFun m (x + y) = poleFlipFun m x + poleFlipFun m y := by
  sorry

lemma poleFlip_map_smul (m : ℕ) (c : ℝ) (x : EuclideanSpace ℝ (Fin (m + 1))) :
    poleFlipFun m (c • x) = c • poleFlipFun m x := by
  sorry

noncomputable def poleFlipCLM (m : ℕ) :
    EuclideanSpace ℝ (Fin (m + 1)) →L[ℝ] EuclideanSpace ℝ (Fin (m + 1)) :=
  LinearMap.toContinuousLinearMap ⟨⟨poleFlipFun m, poleFlip_map_add m⟩, poleFlip_map_smul m⟩

lemma poleFlipCLM_invol (m : ℕ) (x : EuclideanSpace ℝ (Fin (m + 1))) :
    poleFlipCLM m (poleFlipCLM m x) = x := by
  sorry

lemma poleFlip_norm {m : ℕ} {r : ℝ} (p : RoundSphere m r) : ‖poleFlipCLM m p.val‖ = r := by
  sorry

noncomputable def poleFlip (m : ℕ) (r : ℝ) (p : RoundSphere m r) : RoundSphere m r :=
  ⟨poleFlipCLM m p.val, poleFlip_norm p⟩

lemma poleFlip_cont (m : ℕ) (r : ℝ) : Continuous (poleFlip m r) := by
  sorry

noncomputable def stereoFwd (m : ℕ) (r : ℝ) (p : RoundSphere m r) : EuclideanSpace ℝ (Fin m) :=
  WithLp.toLp 2 (fun i : Fin m => p.val.ofLp i.succ / (r - p.val.ofLp 0))

noncomputable def stereoInvVec (m : ℕ) (r : ℝ) (u : EuclideanSpace ℝ (Fin m)) :
    EuclideanSpace ℝ (Fin (m + 1)) :=
  WithLp.toLp 2 (Fin.cases (r * (‖u‖ ^ 2 - 1) / (‖u‖ ^ 2 + 1))
    (fun i : Fin m => 2 * r * u.ofLp i / (‖u‖ ^ 2 + 1)))

lemma stereoInvVec_norm (m : ℕ) {r : ℝ} (hr : 0 < r) (u : EuclideanSpace ℝ (Fin m)) :
    ‖stereoInvVec m r u‖ = r := by
  sorry

noncomputable def stereoInvPt (m : ℕ) (r : ℝ) [hr : Fact (0 < r)]
    (u : EuclideanSpace ℝ (Fin m)) : RoundSphere m r :=
  ⟨stereoInvVec m r u, stereoInvVec_norm m hr.out u⟩

lemma stereoInvPt_zero_ne (m : ℕ) (r : ℝ) [hr : Fact (0 < r)]
    (u : EuclideanSpace ℝ (Fin m)) : (stereoInvPt m r u).val.ofLp 0 ≠ r := by
  sorry

lemma stereo_right_inv (m : ℕ) (r : ℝ) [hr : Fact (0 < r)]
    (u : EuclideanSpace ℝ (Fin m)) : stereoFwd m r (stereoInvPt m r u) = u := by
  sorry

lemma stereo_left_inv (m : ℕ) (r : ℝ) [hr : Fact (0 < r)] {p : RoundSphere m r}
    (hp : p.val.ofLp 0 ≠ r) : stereoInvPt m r (stereoFwd m r p) = p := by
  sorry

lemma stereoN_cont_toFun (m : ℕ) (r : ℝ) :
    ContinuousOn (stereoFwd m r) {p : RoundSphere m r | p.val.ofLp 0 ≠ r} := by
  sorry

lemma stereoN_cont_invFun (m : ℕ) (r : ℝ) [Fact (0 < r)] :
    Continuous (stereoInvPt m r) := by
  sorry

noncomputable def stereoN (m : ℕ) (r : ℝ) [Fact (0 < r)] :
    OpenPartialHomeomorph (RoundSphere m r) (EuclideanSpace ℝ (Fin m)) where
  toFun := stereoFwd m r
  invFun := stereoInvPt m r
  source := {p | p.val.ofLp 0 ≠ r}
  target := univ
  map_source' _ _ := mem_univ _
  map_target' u _ := stereoInvPt_zero_ne m r u
  left_inv' _ hp := stereo_left_inv m r hp
  right_inv' u _ := stereo_right_inv m r u
  open_source := isOpen_ne.preimage <| (EuclideanSpace.proj 0).continuous.comp
    (isEmbedding_roundSphere_val m r).continuous
  open_target := isOpen_univ
  continuousOn_toFun := stereoN_cont_toFun m r
  continuousOn_invFun := (stereoN_cont_invFun m r).continuousOn

noncomputable def stereoS (m : ℕ) (r : ℝ) [Fact (0 < r)] :
    OpenPartialHomeomorph (RoundSphere m r) (EuclideanSpace ℝ (Fin m)) where
  toFun p := stereoFwd m r (poleFlip m r p)
  invFun u := poleFlip m r (stereoInvPt m r u)
  source := {p | p.val.ofLp 0 ≠ -r}
  target := univ
  map_source' _ _ := mem_univ _
  map_target' u _ h := stereoInvPt_zero_ne m r u (neg_inj.mp h)
  left_inv' p hp := (congrArg (poleFlip m r) (stereo_left_inv m r
    (fun h => hp (neg_eq_iff_eq_neg.mp h)))).trans (sphere_ext (poleFlipCLM_invol m p.val))
  right_inv' u _ := (congrArg (stereoFwd m r)
    (sphere_ext (poleFlipCLM_invol m (stereoInvVec m r u)))).trans (stereo_right_inv m r u)
  open_source := isOpen_ne.preimage <| (EuclideanSpace.proj 0).continuous.comp
    (isEmbedding_roundSphere_val m r).continuous
  open_target := isOpen_univ
  continuousOn_toFun := (stereoN_cont_toFun m r).comp (poleFlip_cont m r).continuousOn
    fun _ hp h => hp (neg_eq_iff_eq_neg.mp h)
  continuousOn_invFun := ((poleFlip_cont m r).comp (stereoN_cont_invFun m r)).continuousOn

lemma sphere_chart_mem_atlas (m : ℕ) (r : ℝ) [Fact (0 < r)] (p : RoundSphere m r) :
    @ite _ (p.val.ofLp 0 = r) (Classical.propDecidable _) (stereoS m r) (stereoN m r) ∈
      ({stereoN m r, stereoS m r} : Set (OpenPartialHomeomorph _ _)) := by
  sorry

lemma sphere_mem_chart_source (m : ℕ) (r : ℝ) [hr : Fact (0 < r)] (p : RoundSphere m r) :
    p ∈ (@ite _ (p.val.ofLp 0 = r) (Classical.propDecidable _)
      (stereoS m r) (stereoN m r)).source := by
  sorry

noncomputable instance instChartedSpaceRoundSphere (m : ℕ) (r : ℝ) [Fact (0 < r)] :
    ChartedSpace (EuclideanSpace ℝ (Fin m)) (RoundSphere m r) where
  atlas := {stereoN m r, stereoS m r}
  chartAt p := @ite _ (p.val.ofLp 0 = r) (Classical.propDecidable _) (stereoS m r) (stereoN m r)
  mem_chart_source p := sphere_mem_chart_source m r p
  chart_mem_atlas p := sphere_chart_mem_atlas m r p

lemma roundSphere_isManifold (m : ℕ) (r : ℝ) [Fact (0 < r)] :
    IsManifold (𝓡 m) ∞ (RoundSphere m r) := by
  sorry

instance instIsManifoldRoundSphere (m : ℕ) (r : ℝ) [Fact (0 < r)] :
    IsManifold (𝓡 m) ∞ (RoundSphere m r) :=
  roundSphere_isManifold m r

lemma roundSphere_connectedSpace (m : ℕ) (r : ℝ) [NeZero m] [Fact (0 < r)] :
    ConnectedSpace (RoundSphere m r) := by
  sorry

instance instConnectedSpaceRoundSphere (m : ℕ) (r : ℝ) [hm : NeZero m] [hr : Fact (0 < r)] :
    ConnectedSpace (RoundSphere m r) :=
  roundSphere_connectedSpace m r

theorem roundSphere_simplyConnected {m : ℕ} (hm : 2 ≤ m) (r : ℝ) [hr : Fact (0 < r)] :
    SimplyConnectedSpace (RoundSphere m r) := by
  sorry

instance instSimplyConnectedRoundSphere (m : ℕ) (r : ℝ) [hm : Fact (2 ≤ m)] [Fact (0 < r)] :
    SimplyConnectedSpace (RoundSphere m r) :=
  roundSphere_simplyConnected hm.out r

noncomputable def stereoProjFun (m : ℕ) (r : ℝ) (u : EuclideanSpace ℝ (Fin m))
    (w : EuclideanSpace ℝ (Fin (m + 1))) : EuclideanSpace ℝ (Fin m) :=
  WithLp.toLp 2 fun i => (w.ofLp 0 * u.ofLp i + (‖u‖ ^ 2 + 1) / 2 * w.ofLp i.succ -
    (∑ j, w.ofLp j.succ * u.ofLp j) * u.ofLp i) / r

lemma stereoProjD_add (m : ℕ) (r : ℝ) (u : EuclideanSpace ℝ (Fin m))
    (w₁ w₂ : EuclideanSpace ℝ (Fin (m + 1))) :
    stereoProjFun m r u (w₁ + w₂) = stereoProjFun m r u w₁ + stereoProjFun m r u w₂ := by
  sorry

lemma stereoProjD_smul (m : ℕ) (r : ℝ) (u : EuclideanSpace ℝ (Fin m)) (c : ℝ)
    (w : EuclideanSpace ℝ (Fin (m + 1))) :
    stereoProjFun m r u (c • w) = c • stereoProjFun m r u w := by
  sorry

noncomputable def stereoProjD (m : ℕ) (r : ℝ) (u : EuclideanSpace ℝ (Fin m)) :
    EuclideanSpace ℝ (Fin (m + 1)) →L[ℝ] EuclideanSpace ℝ (Fin m) :=
  LinearMap.toContinuousLinearMap
    ⟨⟨stereoProjFun m r u, stereoProjD_add m r u⟩, stereoProjD_smul m r u⟩

noncomputable def sphereEmb (m : ℕ) (r : ℝ) [Fact (0 < r)] (p : RoundSphere m r) :
    TangentSpace (𝓡 m) p →L[ℝ] EuclideanSpace ℝ (Fin (m + 1)) :=
  mfderiv (𝓡 m) (𝓡 (m + 1)) RoundSphere.val p

noncomputable def spherePrj (m : ℕ) (r : ℝ) [Fact (0 < r)] (p : RoundSphere m r) :
    EuclideanSpace ℝ (Fin (m + 1)) →L[ℝ] TangentSpace (𝓡 m) p :=
  @ite _ (p.val.ofLp 0 = r) (Classical.propDecidable _)
    ((stereoProjD m r (stereoS m r p)).comp (poleFlipCLM m))
    (stereoProjD m r (stereoN m r p))

noncomputable def eucInnerCLM (k : ℕ) :
    EuclideanSpace ℝ (Fin k) →L[ℝ] EuclideanSpace ℝ (Fin k) →L[ℝ] ℝ :=
  LinearMap.toContinuousLinearMap
    { toFun := fun v => innerSL ℝ v
      map_add' := fun u v => map_add (innerSL ℝ) u v
      map_smul' := fun c v => map_smul (innerSL ℝ) c v }

noncomputable def sphereInnerCLM (m : ℕ) (r : ℝ) [Fact (0 < r)] (p : RoundSphere m r) :
    TangentSpace (𝓡 m) p →L[ℝ] TangentSpace (𝓡 m) p →L[ℝ] ℝ :=
  let L : EuclideanSpace ℝ (Fin m) →L[ℝ] EuclideanSpace ℝ (Fin (m + 1)) := sphereEmb m r p
  ((eucInnerCLM (m + 1)).bilinearComp L L :
    EuclideanSpace ℝ (Fin m) →L[ℝ] EuclideanSpace ℝ (Fin m) →L[ℝ] ℝ)

lemma sphereMetric_pos (m : ℕ) (r : ℝ) [hr : Fact (0 < r)] (p : RoundSphere m r)
    (v : TangentSpace (𝓡 m) p) (hv : v ≠ 0) : 0 < sphereInnerCLM m r p v v := by
  sorry

lemma sphereMetric_smooth (m : ℕ) (r : ℝ) [Fact (0 < r)] :
    ContMDiff (𝓡 m)
      ((𝓡 m).prod 𝓘(ℝ, EuclideanSpace ℝ (Fin m) →L[ℝ] EuclideanSpace ℝ (Fin m) →L[ℝ] ℝ)) ∞
      (fun p : RoundSphere m r =>
        TotalSpace.mk' (EuclideanSpace ℝ (Fin m) →L[ℝ] EuclideanSpace ℝ (Fin m) →L[ℝ] ℝ) p
          (sphereInnerCLM m r p)) := by
  sorry

noncomputable def roundSphereMetric (m : ℕ) (r : ℝ) [Fact (0 < r)] :
    ContMDiffRiemannianMetric (𝓡 m) ∞ (EuclideanSpace ℝ (Fin m))
      (TangentSpace (𝓡 m) : RoundSphere m r → Type _) where
  inner p := sphereInnerCLM m r p
  symm p v w := real_inner_comm (sphereEmb m r p w) (sphereEmb m r p v)
  pos p v hv := sphereMetric_pos m r p v hv
  isVonNBounded p := posDef_isVonNBounded (sphereMetric_pos m r p)
  contMDiff := sphereMetric_smooth m r

noncomputable instance instRiemannianBundleRoundSphere (m : ℕ) (r : ℝ) [Fact (0 < r)] :
    RiemannianBundle (TangentSpace (𝓡 m) : RoundSphere m r → Type _) :=
  ⟨(roundSphereMetric m r).toRiemannianMetric⟩

instance instIsContMDiffRiemannianRoundSphere (m : ℕ) (r : ℝ) [Fact (0 < r)] :
    IsContMDiffRiemannianBundle (𝓡 m) ∞ (EuclideanSpace ℝ (Fin m))
      (TangentSpace (𝓡 m) : RoundSphere m r → Type _) :=
  ⟨(roundSphereMetric m r).inner, (roundSphereMetric m r).contMDiff, fun _ _ _ => rfl⟩

instance instIsContinuousRiemannianRoundSphere (m : ℕ) (r : ℝ) [Fact (0 < r)] :
    IsContinuousRiemannianBundle (EuclideanSpace ℝ (Fin m))
      (TangentSpace (𝓡 m) : RoundSphere m r → Type _) :=
  ⟨(roundSphereMetric m r).inner, (roundSphereMetric m r).contMDiff.continuous, fun _ _ _ => rfl⟩

lemma roundSphere_riemannianEDist_ne_top (m : ℕ) (r : ℝ) [NeZero m] [Fact (0 < r)]
    (p q : RoundSphere m r) : riemannianEDist (𝓡 m) p q ≠ ⊤ := by
  sorry

noncomputable instance instMetricSpaceRoundSphere (m : ℕ) (r : ℝ) [NeZero m] [Fact (0 < r)] :
    MetricSpace (RoundSphere m r) :=
  (EMetricSpace.ofRiemannianMetric (𝓡 m) (RoundSphere m r)).toMetricSpace
    (roundSphere_riemannianEDist_ne_top m r)

instance instIsRiemannianManifoldRoundSphere (m : ℕ) (r : ℝ) [NeZero m] [Fact (0 < r)] :
    IsRiemannianManifold (𝓡 m) (RoundSphere m r) := ⟨fun _ _ => rfl⟩

theorem roundSphere_dist_and_diam (m : ℕ) (r : ℝ) [hm : NeZero m] [hr : Fact (0 < r)] :
    (∀ p q : RoundSphere m r,
      dist p q = r * Real.arccos (@inner ℝ _ _ p.val q.val / r ^ 2)) ∧
    Metric.diam (univ : Set (RoundSphere m r)) = Real.pi * r ∧
    (∀ p q : RoundSphere m r, ∃ γ : ℝ → RoundSphere m r,
      ContMDiff 𝓘(ℝ, ℝ) (𝓡 m) ∞ γ ∧ γ 0 = p ∧ γ 1 = q ∧
      ∀ t : ℝ, ‖mfderiv 𝓘(ℝ, ℝ) (𝓡 m) γ t 1‖ = dist p q) := by
  sorry

noncomputable def sphereCovOp (m : ℕ) (r : ℝ) [Fact (0 < r)]
    (Y : (p : RoundSphere m r) → TangentSpace (𝓡 m) p) (p : RoundSphere m r) :
    TangentSpace (𝓡 m) p →L[ℝ] TangentSpace (𝓡 m) p :=
  (spherePrj m r p).comp (mfderiv (𝓡 m) (𝓡 (m + 1)) (fun q => sphereEmb m r q (Y q)) p)

lemma sphereCov_add (m : ℕ) (r : ℝ) [Fact (0 < r)]
    (Y Z : (p : RoundSphere m r) → TangentSpace (𝓡 m) p) (p : RoundSphere m r)
    (hY : MDifferentiableAt (𝓡 m) ((𝓡 m).prod 𝓘(ℝ, EuclideanSpace ℝ (Fin m)))
      (fun q => (Y q : TangentBundle (𝓡 m) (RoundSphere m r))) p)
    (hZ : MDifferentiableAt (𝓡 m) ((𝓡 m).prod 𝓘(ℝ, EuclideanSpace ℝ (Fin m)))
      (fun q => (Z q : TangentBundle (𝓡 m) (RoundSphere m r))) p) :
    sphereCovOp m r (Y + Z) p = sphereCovOp m r Y p + sphereCovOp m r Z p := by
  sorry

lemma sphereCov_leibniz (m : ℕ) (r : ℝ) [Fact (0 < r)]
    (f : RoundSphere m r → ℝ) (Y : (p : RoundSphere m r) → TangentSpace (𝓡 m) p)
    (p : RoundSphere m r) (hf : MDifferentiableAt (𝓡 m) 𝓘(ℝ, ℝ) f p)
    (hY : MDifferentiableAt (𝓡 m) ((𝓡 m).prod 𝓘(ℝ, EuclideanSpace ℝ (Fin m)))
      (fun q => (Y q : TangentBundle (𝓡 m) (RoundSphere m r))) p) :
    sphereCovOp m r (f • Y) p =
      f p • sphereCovOp m r Y p + (mvfderiv (𝓡 m) f p).smulRight (Y p) := by
  sorry

noncomputable def roundSphereCov (m : ℕ) (r : ℝ) [Fact (0 < r)] :
    CovariantDerivative (𝓡 m) (EuclideanSpace ℝ (Fin m))
      (TangentSpace (𝓡 m) : RoundSphere m r → Type _) where
  toFun := sphereCovOp m r
  isCovariantDerivativeOnUniv :=
    { add hY hZ _ := sphereCov_add m r _ _ _ hY hZ
      leibniz hY hf _ := sphereCov_leibniz m r _ _ _ hf hY }

def HasAmbientGauss (n N : ℕ) (M : Type*)
    [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin n)) M] [IsManifold (𝓡 n) ∞ M]
    [RiemannianBundle (TangentSpace (𝓡 n) : M → Type _)] (a b s₀ : ℝ) : Prop :=
  ∃ (covD : CovariantDerivative (𝓡 n) (EuclideanSpace ℝ (Fin n)) (TangentSpace (𝓡 n) : M → Type _))
    (emb : (p : M) → TangentSpace (𝓡 n) p →L[ℝ] EuclideanSpace ℝ (Fin N))
    (prj : (p : M) → EuclideanSpace ℝ (Fin N) →L[ℝ] TangentSpace (𝓡 n) p)
    (II : (p : M) → TangentSpace (𝓡 n) p →L[ℝ] TangentSpace (𝓡 n) p →L[ℝ]
      EuclideanSpace ℝ (Fin N)),
    (∀ p u v, @inner ℝ _ _ (emb p u) (emb p v) = @inner ℝ (TangentSpace (𝓡 n) p) _ u v) ∧
    (∀ p w u, @inner ℝ (TangentSpace (𝓡 n) p) _ (prj p w) u = @inner ℝ _ _ w (emb p u)) ∧
    (∀ Y : (p : M) → TangentSpace (𝓡 n) p, IsSmoothVectorField n Y →
      ContMDiff (𝓡 n) (𝓡 N) ∞ (fun p => emb p (Y p))) ∧
    (∀ F : M → EuclideanSpace ℝ (Fin N), ContMDiff (𝓡 n) (𝓡 N) ∞ F →
      IsSmoothVectorField n (fun p => prj p (F p))) ∧
    (∀ p u v, II p u v = II p v u) ∧ (∀ p u v, prj p (II p u v) = 0) ∧
    (∀ Y : (p : M) → TangentSpace (𝓡 n) p, IsSmoothVectorField n Y →
      ∀ p v, mfderiv (𝓡 n) (𝓡 N) (fun q => emb q (Y q)) p v = emb p (covD Y p v) + II p v (Y p)) ∧
    (∀ X Y : (p : M) → TangentSpace (𝓡 n) p,
      IsSmoothVectorField n X → IsSmoothVectorField n Y →
      ∀ p, emb p (VectorField.mlieBracket (𝓡 n) X Y p) =
        (id (α := EuclideanSpace ℝ (Fin N)) (mfderiv (𝓡 n) (𝓡 N) (fun q => emb q (Y q)) p (X p)) -
          id (α := EuclideanSpace ℝ (Fin N))
            (mfderiv (𝓡 n) (𝓡 N) (fun q => emb q (X q)) p (Y p)))) ∧
    (∀ p u v, 0 ≤ @inner ℝ _ _ (II p v v) (II p u u) - @inner ℝ _ _ (II p u v) (II p v u)) ∧
    (∀ (p : M) (f : Fin n → TangentSpace (𝓡 n) p),
      (∀ i j, @inner ℝ (TangentSpace (𝓡 n) p) _ (f i) (f j) = if i = j then 1 else 0) →
      ∀ u,
        a * @inner ℝ (TangentSpace (𝓡 n) p) _ u u ≤
          ∑ i : Fin n, (@inner ℝ _ _ (II p u u) (II p (f i) (f i)) -
            @inner ℝ _ _ (II p (f i) u) (II p u (f i))) ∧
        ∑ i : Fin n, (@inner ℝ _ _ (II p u u) (II p (f i) (f i)) -
            @inner ℝ _ _ (II p (f i) u) (II p u (f i))) ≤
          b * @inner ℝ (TangentSpace (𝓡 n) p) _ u u) ∧
    (∀ (p : M) (f : Fin n → TangentSpace (𝓡 n) p),
      (∀ i j, @inner ℝ (TangentSpace (𝓡 n) p) _ (f i) (f j) = if i = j then 1 else 0) →
      s₀ ≤ ∑ j : Fin n, ∑ i : Fin n,
        (@inner ℝ _ _ (II p (f j) (f j)) (II p (f i) (f i)) -
          @inner ℝ _ _ (II p (f i) (f j)) (II p (f j) (f i))))

theorem hasCurvatureRegime_of_ambientGauss {n N : ℕ} {M : Type*}
    [TopologicalSpace M] [T2Space M] [ChartedSpace (EuclideanSpace ℝ (Fin n)) M]
    [IsManifold (𝓡 n) ∞ M] [RiemannianBundle (TangentSpace (𝓡 n) : M → Type _)]
    [IsContMDiffRiemannianBundle (𝓡 n) ∞ (EuclideanSpace ℝ (Fin n))
      (TangentSpace (𝓡 n) : M → Type _)]
    {a b s₀ : ℝ} (h : HasAmbientGauss n N M a b s₀) :
    HasCurvatureRegime n M a b s₀ := by
  sorry

theorem roundSphere_curvature (m : ℕ) (r : ℝ) [Fact (0 < r)] :
    (∀ (x : RoundSphere m r) (E : Fin m → (y : RoundSphere m r) → TangentSpace (𝓡 m) y),
      IsSmoothOrthonormalFrameAt m x E →
        (∀ V : (y : RoundSphere m r) → TangentSpace (𝓡 m) y, IsSmoothVectorField m V →
          ricciQuadratic m (roundSphereCov m r) E V x = ((m : ℝ) - 1) / r ^ 2 * ‖V x‖ ^ 2) ∧
        scalarCurvatureAt m (roundSphereCov m r) E x = (m : ℝ) * ((m : ℝ) - 1) / r ^ 2) ∧
    HasCurvatureRegime m (RoundSphere m r)
      (((m : ℝ) - 1) / r ^ 2) (((m : ℝ) - 1) / r ^ 2) ((m : ℝ) * ((m : ℝ) - 1) / r ^ 2) := by
  sorry

noncomputable def stereoDensity (m : ℕ) (r : ℝ) (u : EuclideanSpace ℝ (Fin m)) : ℝ≥0∞ :=
  ENNReal.ofReal ((2 * r / (‖u‖ ^ 2 + 1)) ^ m)

noncomputable def roundSphereVolume (m : ℕ) (r : ℝ) [Fact (0 < r)] :
    Measure (RoundSphere m r) :=
  (volume.withDensity (stereoDensity m r)).map (stereoN m r).symm

theorem roundSphere_isRiemannianVolume_and_total (m : ℕ) (r : ℝ)
    [hm : NeZero m] [hr : Fact (0 < r)] :
    IsRiemannianVolume m (RoundSphere m r) (roundSphereVolume m r) ∧
    roundSphereVolume m r univ = ENNReal.ofReal (r ^ m * unitSphereVolume m) ∧
    (roundSphereVolume m r univ).toReal = r ^ m * unitSphereVolume m := by
  sorry

theorem unitSphere_calibration (n : ℕ) [NeZero n] :
    let _ : Fact ((0 : ℝ) < 1) := ⟨zero_lt_one⟩
    IsRiemannianVolume n (RoundSphere n 1) (roundSphereVolume n 1) ∧
    Metric.diam (univ : Set (RoundSphere n 1)) = Real.pi ∧
    HasCurvatureRegime n (RoundSphere n 1) ((n : ℝ) - 1) ((n : ℝ) - 1)
      ((n : ℝ) * ((n : ℝ) - 1)) ∧
    HasNonnegRicciAndScalarAtLeast n (RoundSphere n 1) ((n : ℝ) * ((n : ℝ) - 1)) ∧
    (roundSphereVolume n 1 univ).toReal = unitSphereVolume n := by
  sorry

noncomputable def intVec {k : ℕ} (z : Fin k → ℤ) : EuclideanSpace ℝ (Fin k) :=
  WithLp.toLp 2 fun i => z i

noncomputable def latticeCovolume (k : ℕ)
    (B : EuclideanSpace ℝ (Fin k) ≃L[ℝ] EuclideanSpace ℝ (Fin k)) : ℝ :=
  |LinearMap.det B.toLinearMap|

noncomputable def latticeCoveringRadius (k : ℕ)
    (B : EuclideanSpace ℝ (Fin k) ≃L[ℝ] EuclideanSpace ℝ (Fin k)) : ℝ :=
  sSup (range fun x => sInf (range fun z : Fin k → ℤ => ‖x - B (intVec z)‖))

noncomputable def latticeCoveringDensity (k : ℕ)
    (B : EuclideanSpace ℝ (Fin k) ≃L[ℝ] EuclideanSpace ℝ (Fin k)) : ℝ :=
  unitBallVolume k * latticeCoveringRadius k B ^ k / latticeCovolume k B

lemma latticeCovolume_pos (k : ℕ)
    (B : EuclideanSpace ℝ (Fin k) ≃L[ℝ] EuclideanSpace ℝ (Fin k)) : 0 < latticeCovolume k B := by
  sorry

noncomputable def latticeDist (k : ℕ) (B : EuclideanSpace ℝ (Fin k) ≃L[ℝ] EuclideanSpace ℝ (Fin k))
    (x : EuclideanSpace ℝ (Fin k)) : ℝ := sInf (range fun z : Fin k → ℤ => ‖x - B (intVec z)‖)

noncomputable def latticeSep (k : ℕ)
    (B : EuclideanSpace ℝ (Fin k) ≃L[ℝ] EuclideanSpace ℝ (Fin k)) : ℝ :=
  (4 * max (1 : ℝ) ‖B.symm.toContinuousLinearMap‖)⁻¹

lemma latticeCoveringRadius_pos (k : ℕ) [hk : NeZero k]
    (B : EuclideanSpace ℝ (Fin k) ≃L[ℝ] EuclideanSpace ℝ (Fin k)) :
    0 < latticeCoveringRadius k B := by
  sorry

lemma torusRel_iseqv {k : ℕ} (B : EuclideanSpace ℝ (Fin k) ≃L[ℝ] EuclideanSpace ℝ (Fin k)) :
    Equivalence (fun x y => ∃ z : Fin k → ℤ, x - y = B (intVec z)) := by
  sorry

noncomputable def torusSetoid (k : ℕ)
    (B : EuclideanSpace ℝ (Fin k) ≃L[ℝ] EuclideanSpace ℝ (Fin k)) :
    Setoid (EuclideanSpace ℝ (Fin k)) :=
  ⟨fun x y => ∃ z : Fin k → ℤ, x - y = B (intVec z), torusRel_iseqv B⟩

def LatticeTorus (k : ℕ) (B : EuclideanSpace ℝ (Fin k) ≃L[ℝ] EuclideanSpace ℝ (Fin k)) : Type :=
  Quotient (torusSetoid k B)

noncomputable def torusMk {k : ℕ} {B : EuclideanSpace ℝ (Fin k) ≃L[ℝ] EuclideanSpace ℝ (Fin k)}
    (x : EuclideanSpace ℝ (Fin k)) : LatticeTorus k B :=
  Quotient.mk (torusSetoid k B) x

lemma torusDist_wd {k : ℕ} (B : EuclideanSpace ℝ (Fin k) ≃L[ℝ] EuclideanSpace ℝ (Fin k))
    {x₁ y₁ x₂ y₂ : EuclideanSpace ℝ (Fin k)} (hx : (torusSetoid k B).r x₁ x₂)
    (hy : (torusSetoid k B).r y₁ y₂) : latticeDist k B (x₁ - y₁) = latticeDist k B (x₂ - y₂) := by
  sorry

noncomputable def torusDistFun (k : ℕ) (B : EuclideanSpace ℝ (Fin k) ≃L[ℝ] EuclideanSpace ℝ (Fin k))
    (p q : LatticeTorus k B) : ℝ :=
  Quotient.liftOn₂ p q (fun x y => latticeDist k B (x - y)) fun _ _ _ _ => torusDist_wd B

lemma torusDist_axioms {k : ℕ} (B : EuclideanSpace ℝ (Fin k) ≃L[ℝ] EuclideanSpace ℝ (Fin k)) :
    (∀ p, torusDistFun k B p p = 0) ∧ (∀ p q, torusDistFun k B p q = torusDistFun k B q p) ∧
      (∀ p q s, torusDistFun k B p s ≤ torusDistFun k B p q + torusDistFun k B q s) ∧
      ∀ ⦃p q⦄, torusDistFun k B p q = 0 → p = q := by
  sorry

noncomputable instance instMetricSpaceLatticeTorus (k : ℕ)
    (B : EuclideanSpace ℝ (Fin k) ≃L[ℝ] EuclideanSpace ℝ (Fin k)) :
    MetricSpace (LatticeTorus k B) where
  dist := torusDistFun k B
  dist_self := (torusDist_axioms B).1
  dist_comm := (torusDist_axioms B).2.1
  dist_triangle := (torusDist_axioms B).2.2.1
  eq_of_dist_eq_zero h := (torusDist_axioms B).2.2.2 h

lemma continuous_torusMk (k : ℕ) (B : EuclideanSpace ℝ (Fin k) ≃L[ℝ] EuclideanSpace ℝ (Fin k)) :
    Continuous (torusMk (k := k) (B := B)) := by
  sorry

open Metric in
lemma torusMk_ball_bij {k : ℕ} {B : EuclideanSpace ℝ (Fin k) ≃L[ℝ] EuclideanSpace ℝ (Fin k)}
    (x₀ : EuclideanSpace ℝ (Fin k)) {q : LatticeTorus k B}
    (hq : q ∈ ball (torusMk (B := B) x₀) (latticeSep k B)) :
    ∃! u, u ∈ ball x₀ (latticeSep k B) ∧ torusMk (B := B) u = q := by
  sorry

noncomputable def torusChartFun (k : ℕ)
    (B : EuclideanSpace ℝ (Fin k) ≃L[ℝ] EuclideanSpace ℝ (Fin k))
    (x₀ : EuclideanSpace ℝ (Fin k)) (q : LatticeTorus k B) : EuclideanSpace ℝ (Fin k) :=
  @dite _ (q ∈ Metric.ball (torusMk (B := B) x₀) (latticeSep k B)) (Classical.propDecidable _)
    (fun hq => (torusMk_ball_bij x₀ hq).exists.choose) (fun _ => x₀)

open Metric in
lemma torusChartFun_spec {k : ℕ} {B : EuclideanSpace ℝ (Fin k) ≃L[ℝ] EuclideanSpace ℝ (Fin k)}
    (x₀ : EuclideanSpace ℝ (Fin k)) {q : LatticeTorus k B}
    (hq : q ∈ ball (torusMk (B := B) x₀) (latticeSep k B)) :
    torusChartFun k B x₀ q ∈ ball x₀ (latticeSep k B) ∧
      torusMk (B := B) (torusChartFun k B x₀ q) = q := by
  sorry

open Metric in
lemma torusChartFun_props {k : ℕ} (B : EuclideanSpace ℝ (Fin k) ≃L[ℝ] EuclideanSpace ℝ (Fin k))
    (x₀ : EuclideanSpace ℝ (Fin k)) :
    MapsTo (torusMk (B := B)) (ball x₀ (latticeSep k B)) (ball (torusMk x₀) (latticeSep k B)) ∧
      (∀ ⦃u⦄, u ∈ ball x₀ (latticeSep k B) → torusChartFun k B x₀ (torusMk u) = u) ∧
      ContinuousOn (torusChartFun k B x₀) (ball (torusMk x₀) (latticeSep k B)) := by
  sorry

noncomputable def torusBallChart (k : ℕ)
    (B : EuclideanSpace ℝ (Fin k) ≃L[ℝ] EuclideanSpace ℝ (Fin k)) (x₀ : EuclideanSpace ℝ (Fin k)) :
    OpenPartialHomeomorph (LatticeTorus k B) (EuclideanSpace ℝ (Fin k)) where
  toFun := torusChartFun k B x₀
  invFun := torusMk
  source := Metric.ball (torusMk x₀) (latticeSep k B)
  target := Metric.ball x₀ (latticeSep k B)
  map_source' _ hq := (torusChartFun_spec x₀ hq).1
  map_target' := (torusChartFun_props B x₀).1
  left_inv' _ hq := (torusChartFun_spec x₀ hq).2
  right_inv' _ hu := (torusChartFun_props B x₀).2.1 hu
  open_source := Metric.isOpen_ball
  open_target := Metric.isOpen_ball
  continuousOn_toFun := (torusChartFun_props B x₀).2.2
  continuousOn_invFun := (continuous_torusMk k B).continuousOn

lemma torus_mem_chart_source {k : ℕ}
    (B : EuclideanSpace ℝ (Fin k) ≃L[ℝ] EuclideanSpace ℝ (Fin k)) (p : LatticeTorus k B) :
    p ∈ (torusBallChart k B (Quotient.out p)).source := by
  sorry

noncomputable instance instChartedSpaceLatticeTorus (k : ℕ)
    (B : EuclideanSpace ℝ (Fin k) ≃L[ℝ] EuclideanSpace ℝ (Fin k)) :
    ChartedSpace (EuclideanSpace ℝ (Fin k)) (LatticeTorus k B) where
  atlas := range (torusBallChart k B)
  chartAt p := torusBallChart k B (Quotient.out p)
  mem_chart_source := torus_mem_chart_source B
  chart_mem_atlas p := ⟨Quotient.out p, rfl⟩

lemma isManifold_latticeTorus {k : ℕ}
    (B : EuclideanSpace ℝ (Fin k) ≃L[ℝ] EuclideanSpace ℝ (Fin k)) :
    IsManifold (𝓡 k) ∞ (LatticeTorus k B) := by
  sorry

instance instIsManifoldLatticeTorus (k : ℕ)
    (B : EuclideanSpace ℝ (Fin k) ≃L[ℝ] EuclideanSpace ℝ (Fin k)) :
    IsManifold (𝓡 k) ∞ (LatticeTorus k B) := isManifold_latticeTorus B

lemma compactSpace_latticeTorus {k : ℕ}
    (B : EuclideanSpace ℝ (Fin k) ≃L[ℝ] EuclideanSpace ℝ (Fin k)) :
    CompactSpace (LatticeTorus k B) := by
  sorry

instance instCompactSpaceLatticeTorus (k : ℕ)
    (B : EuclideanSpace ℝ (Fin k) ≃L[ℝ] EuclideanSpace ℝ (Fin k)) :
    CompactSpace (LatticeTorus k B) := compactSpace_latticeTorus B

instance instConnectedSpaceLatticeTorus (k : ℕ)
    (B : EuclideanSpace ℝ (Fin k) ≃L[ℝ] EuclideanSpace ℝ (Fin k)) :
    ConnectedSpace (LatticeTorus k B) :=
  Surjective.connectedSpace Quotient.exists_rep (continuous_torusMk k B)

lemma secondCountable_latticeTorus {k : ℕ}
    (B : EuclideanSpace ℝ (Fin k) ≃L[ℝ] EuclideanSpace ℝ (Fin k)) :
    SecondCountableTopology (LatticeTorus k B) := by
  sorry

noncomputable instance instSecondCountableLatticeTorus (k : ℕ)
    (B : EuclideanSpace ℝ (Fin k) ≃L[ℝ] EuclideanSpace ℝ (Fin k)) :
    SecondCountableTopology (LatticeTorus k B) := secondCountable_latticeTorus B

noncomputable instance instMeasurableSpaceLatticeTorus (k : ℕ)
    (B : EuclideanSpace ℝ (Fin k) ≃L[ℝ] EuclideanSpace ℝ (Fin k)) :
    MeasurableSpace (LatticeTorus k B) := borel _

instance instBorelSpaceLatticeTorus (k : ℕ)
    (B : EuclideanSpace ℝ (Fin k) ≃L[ℝ] EuclideanSpace ℝ (Fin k)) :
    BorelSpace (LatticeTorus k B) := ⟨rfl⟩

lemma torusMetric_smooth_sec {k : ℕ} (B : EuclideanSpace ℝ (Fin k) ≃L[ℝ] EuclideanSpace ℝ (Fin k)) :
    ContMDiff (𝓡 k) ((𝓡 k).prod
      𝓘(ℝ, EuclideanSpace ℝ (Fin k) →L[ℝ] EuclideanSpace ℝ (Fin k) →L[ℝ] ℝ)) ∞
      (fun q : LatticeTorus k B => (⟨q, (eucInnerCLM k :
        TangentSpace (𝓡 k) q →L[ℝ] TangentSpace (𝓡 k) q →L[ℝ] ℝ)⟩ : TotalSpace
        (EuclideanSpace ℝ (Fin k) →L[ℝ] EuclideanSpace ℝ (Fin k) →L[ℝ] ℝ)
        fun x : LatticeTorus k B => TangentSpace (𝓡 k) x →L[ℝ] TangentSpace (𝓡 k) x →L[ℝ] ℝ)) := by
  sorry

noncomputable def latticeTorusMetric (k : ℕ)
    (B : EuclideanSpace ℝ (Fin k) ≃L[ℝ] EuclideanSpace ℝ (Fin k)) :
    ContMDiffRiemannianMetric (𝓡 k) ∞ (EuclideanSpace ℝ (Fin k))
      (TangentSpace (𝓡 k) : LatticeTorus k B → Type _) where
  inner p := (eucInnerCLM k : TangentSpace (𝓡 k) p →L[ℝ] TangentSpace (𝓡 k) p →L[ℝ] ℝ)
  symm _ v w := real_inner_comm (F := EuclideanSpace ℝ (Fin k)) w v
  pos _ _ hv := (real_inner_self_pos (F := EuclideanSpace ℝ (Fin k))).mpr hv
  isVonNBounded _ := posDef_isVonNBounded fun _ =>
    (real_inner_self_pos (F := EuclideanSpace ℝ (Fin k))).mpr
  contMDiff p := torusMetric_smooth_sec B p

noncomputable instance instRiemannianBundleLatticeTorus (k : ℕ)
    (B : EuclideanSpace ℝ (Fin k) ≃L[ℝ] EuclideanSpace ℝ (Fin k)) :
    RiemannianBundle (TangentSpace (𝓡 k) : LatticeTorus k B → Type _) :=
  ⟨(latticeTorusMetric k B).toRiemannianMetric⟩

instance instIsContMDiffRiemannianLatticeTorus (k : ℕ)
    (B : EuclideanSpace ℝ (Fin k) ≃L[ℝ] EuclideanSpace ℝ (Fin k)) :
    IsContMDiffRiemannianBundle (𝓡 k) ∞ (EuclideanSpace ℝ (Fin k))
      (TangentSpace (𝓡 k) : LatticeTorus k B → Type _) :=
  ⟨(latticeTorusMetric k B).inner, (latticeTorusMetric k B).contMDiff, fun _ _ _ => rfl⟩

instance instIsContinuousRiemannianLatticeTorus (k : ℕ)
    (B : EuclideanSpace ℝ (Fin k) ≃L[ℝ] EuclideanSpace ℝ (Fin k)) :
    IsContinuousRiemannianBundle (EuclideanSpace ℝ (Fin k))
      (TangentSpace (𝓡 k) : LatticeTorus k B → Type _) :=
  ⟨(latticeTorusMetric k B).inner, (latticeTorusMetric k B).contMDiff.continuous, fun _ _ _ => rfl⟩

open Metric intervalIntegral in
lemma torus_riemannianEDist_eq {k : ℕ} (B : EuclideanSpace ℝ (Fin k) ≃L[ℝ] EuclideanSpace ℝ (Fin k))
    (p q : LatticeTorus k B) : riemannianEDist (𝓡 k) p q = edist p q := by
  sorry

instance instIsRiemannianManifoldLatticeTorus (k : ℕ)
    (B : EuclideanSpace ℝ (Fin k) ≃L[ℝ] EuclideanSpace ℝ (Fin k)) :
    IsRiemannianManifold (𝓡 k) (LatticeTorus k B) where
  out p q := (torus_riemannianEDist_eq B p q).symm

theorem latticeTorus_diam_and_geodesic (k : ℕ)
    (B : EuclideanSpace ℝ (Fin k) ≃L[ℝ] EuclideanSpace ℝ (Fin k)) :
    Metric.diam (univ : Set (LatticeTorus k B)) = latticeCoveringRadius k B ∧
      ∀ p q : LatticeTorus k B, ∃ γ : ℝ → LatticeTorus k B,
        ContMDiff 𝓘(ℝ, ℝ) (𝓡 k) ∞ γ ∧ γ 0 = p ∧ γ 1 = q ∧
          ∀ t : ℝ, ‖mfderiv 𝓘(ℝ, ℝ) (𝓡 k) γ t (1 : ℝ)‖ = dist p q := by
  sorry

noncomputable def torusVecLift {k : ℕ} {B : EuclideanSpace ℝ (Fin k) ≃L[ℝ] EuclideanSpace ℝ (Fin k)}
    (Y : (p : LatticeTorus k B) → TangentSpace (𝓡 k) p)
    (x : EuclideanSpace ℝ (Fin k)) : EuclideanSpace ℝ (Fin k) :=
  (Y (torusMk (B := B) x) : EuclideanSpace ℝ (Fin k))

noncomputable def torusCovOp (k : ℕ) (B : EuclideanSpace ℝ (Fin k) ≃L[ℝ] EuclideanSpace ℝ (Fin k))
    (Y : (p : LatticeTorus k B) → TangentSpace (𝓡 k) p)
    (p : LatticeTorus k B) : TangentSpace (𝓡 k) p →L[ℝ] TangentSpace (𝓡 k) p :=
  fderiv ℝ (torusVecLift Y) (Quotient.out p)

lemma torusCov_isCov {k : ℕ} (B : EuclideanSpace ℝ (Fin k) ≃L[ℝ] EuclideanSpace ℝ (Fin k)) :
    IsCovariantDerivativeOn (EuclideanSpace ℝ (Fin k)) (torusCovOp k B) univ := by
  sorry

noncomputable def latticeTorusCov (k : ℕ)
    (B : EuclideanSpace ℝ (Fin k) ≃L[ℝ] EuclideanSpace ℝ (Fin k)) :
    CovariantDerivative (𝓡 k) (EuclideanSpace ℝ (Fin k))
      (TangentSpace (𝓡 k) : LatticeTorus k B → Type _) where
  toFun := torusCovOp k B
  isCovariantDerivativeOnUniv := torusCov_isCov B

theorem latticeTorus_flat_curvature (k : ℕ)
    (B : EuclideanSpace ℝ (Fin k) ≃L[ℝ] EuclideanSpace ℝ (Fin k)) :
    IsLeviCivitaConnection k (latticeTorusCov k B) ∧
      (∀ X Y Z : (p : LatticeTorus k B) → TangentSpace (𝓡 k) p,
        IsSmoothVectorField k X → IsSmoothVectorField k Y → IsSmoothVectorField k Z →
        ∀ p : LatticeTorus k B, riemannCurvature k (latticeTorusCov k B) X Y Z p = 0) ∧
      HasCurvatureRegime k (LatticeTorus k B) 0 0 0 := by
  sorry

noncomputable def torusFundDom (k : ℕ)
    (B : EuclideanSpace ℝ (Fin k) ≃L[ℝ] EuclideanSpace ℝ (Fin k)) :
    Set (EuclideanSpace ℝ (Fin k)) :=
  B '' {u : EuclideanSpace ℝ (Fin k) | ∀ i : Fin k, u.ofLp i ∈ Ico (0 : ℝ) 1}

noncomputable def latticeTorusVolume (k : ℕ)
    (B : EuclideanSpace ℝ (Fin k) ≃L[ℝ] EuclideanSpace ℝ (Fin k)) : Measure (LatticeTorus k B) :=
  ((volume : Measure (EuclideanSpace ℝ (Fin k))).restrict (torusFundDom k B)).map torusMk

open Metric in
theorem latticeTorus_volume_and_covering (k : ℕ)
    (B : EuclideanSpace ℝ (Fin k) ≃L[ℝ] EuclideanSpace ℝ (Fin k)) :
    IsRiemannianVolume k (LatticeTorus k B) (latticeTorusVolume k B) ∧
      (latticeTorusVolume k B univ).toReal = latticeCovolume k B ∧
      (1 ≤ k → 1 ≤ latticeCoveringDensity k B) := by
  sorry

noncomputable def orthoLattice (k : ℕ) (L : ℝ) [hL : Fact (0 < L)] :
    EuclideanSpace ℝ (Fin k) ≃L[ℝ] EuclideanSpace ℝ (Fin k) :=
  (Units.mk0 L (ne_of_gt hL.out)) • ContinuousLinearEquiv.refl ℝ (EuclideanSpace ℝ (Fin k))

theorem orthoLattice_invariants (k : ℕ) (L : ℝ) [hL : Fact (0 < L)] :
    latticeCovolume k (orthoLattice k L) = L ^ k ∧
      latticeCoveringRadius k (orthoLattice k L) = Real.sqrt k * L / 2 := by
  sorry

noncomputable def helmertVec (k : ℕ) (j : Fin k) : EuclideanSpace ℝ (Fin (k + 1)) :=
  let d := Real.sqrt (((j.1 : ℝ) + 1) * ((j.1 : ℝ) + 2))
  WithLp.toLp 2 fun i =>
    if i.1 ≤ j.1 then 1 / d else if i.1 = j.1 + 1 then -((j.1 : ℝ) + 1) / d else 0

noncomputable def helmertEmb (k : ℕ) :
    EuclideanSpace ℝ (Fin k) →ₗ[ℝ] EuclideanSpace ℝ (Fin (k + 1)) :=
  ∑ j : Fin k, (EuclideanSpace.proj j).toLinearMap.smulRight (helmertVec k j)

noncomputable def helmertPrj (k : ℕ) :
    EuclideanSpace ℝ (Fin (k + 1)) →ₗ[ℝ] EuclideanSpace ℝ (Fin k) :=
  (WithLp.linearEquiv 2 ℝ (Fin k → ℝ)).symm.toLinearMap.comp
    (LinearMap.pi fun j => (innerSL ℝ (helmertVec k j)).toLinearMap)

noncomputable def permProjH (k : ℕ) (v : EuclideanSpace ℝ (Fin (k + 1))) :
    EuclideanSpace ℝ (Fin (k + 1)) :=
  WithLp.toLp 2 fun i => v.ofLp i - (∑ l, v.ofLp l) / ((k : ℝ) + 1)

noncomputable def permGen (k : ℕ) (j : Fin k) : EuclideanSpace ℝ (Fin (k + 1)) :=
  permProjH k (.single j.castSucc 1)

noncomputable def permFwdLM (k : ℕ) (c : ℝ) :
    EuclideanSpace ℝ (Fin k) →ₗ[ℝ] EuclideanSpace ℝ (Fin k) :=
  c • (helmertPrj k).comp (∑ j, (EuclideanSpace.proj j).toLinearMap.smulRight (permGen k j))

noncomputable def permDual (k : ℕ) (j : Fin k) : EuclideanSpace ℝ (Fin (k + 1)) :=
  .single j.castSucc 1 - .single (Fin.last k) 1

noncomputable def permInvLM (k : ℕ) (c : ℝ) :
    EuclideanSpace ℝ (Fin k) →ₗ[ℝ] EuclideanSpace ℝ (Fin k) :=
  c⁻¹ • (WithLp.linearEquiv 2 ℝ (Fin k → ℝ)).symm.toLinearMap.comp
    (LinearMap.pi fun j => (innerSL ℝ (permDual k j)).toLinearMap.comp (helmertEmb k))

lemma permInv_cancel {k : ℕ} {c : ℝ} (hc : 0 < c) :
    (permFwdLM k c).comp (permInvLM k c) = .id ∧ (permInvLM k c).comp (permFwdLM k c) = .id := by
  sorry

noncomputable def permutohedralLattice (k : ℕ) (c : ℝ) [hc : Fact (0 < c)] :
    EuclideanSpace ℝ (Fin k) ≃L[ℝ] EuclideanSpace ℝ (Fin k) :=
  LinearEquiv.toContinuousLinearEquiv (LinearEquiv.ofLinearMap (permFwdLM k c) (permInvLM k c)
    (permInv_cancel hc.out).1 (permInv_cancel hc.out).2)

open Finset intervalIntegral in
theorem permutohedralLattice_invariants (k : ℕ) [hk : NeZero k] (c : ℝ) [hc : Fact (0 < c)] :
    latticeCovolume k (permutohedralLattice k c) = c ^ k / Real.sqrt ((k : ℝ) + 1) ∧
      latticeCoveringRadius k (permutohedralLattice k c) =
        c * Real.sqrt ((k : ℝ) * ((k : ℝ) + 2) / (12 * ((k : ℝ) + 1))) := by
  sorry

noncomputable def eucJoin (a b : ℕ) (u : EuclideanSpace ℝ (Fin a) × EuclideanSpace ℝ (Fin b)) :
    EuclideanSpace ℝ (Fin (a + b)) := WithLp.toLp 2 (Fin.addCases u.1.ofLp u.2.ofLp)

noncomputable def eucFst (a b : ℕ) (w : EuclideanSpace ℝ (Fin (a + b))) :
    EuclideanSpace ℝ (Fin a) := WithLp.toLp 2 fun i => w.ofLp (Fin.castAdd b i)

noncomputable def eucSnd (a b : ℕ) (w : EuclideanSpace ℝ (Fin (a + b))) :
    EuclideanSpace ℝ (Fin b) := WithLp.toLp 2 fun j => w.ofLp (Fin.natAdd a j)

lemma eucJoin_split (a b : ℕ) (w : EuclideanSpace ℝ (Fin (a + b))) :
    eucJoin a b (eucFst a b w, eucSnd a b w) = w := by
  sorry

lemma eucFst_join (a b : ℕ) (u : EuclideanSpace ℝ (Fin a) × EuclideanSpace ℝ (Fin b)) :
    eucFst a b (eucJoin a b u) = u.1 := by
  sorry

lemma eucSnd_join (a b : ℕ) (u : EuclideanSpace ℝ (Fin a) × EuclideanSpace ℝ (Fin b)) :
    eucSnd a b (eucJoin a b u) = u.2 := by
  sorry

lemma eucJoin_add (a b : ℕ) (u v : EuclideanSpace ℝ (Fin a) × EuclideanSpace ℝ (Fin b)) :
    eucJoin a b (u + v) = eucJoin a b u + eucJoin a b v := by
  sorry

lemma eucJoin_smul (a b : ℕ) (c : ℝ) (u : EuclideanSpace ℝ (Fin a) × EuclideanSpace ℝ (Fin b)) :
    eucJoin a b (c • u) = c • eucJoin a b u := by
  sorry

noncomputable def eucJoinCLE (a b : ℕ) :
    (EuclideanSpace ℝ (Fin a) × EuclideanSpace ℝ (Fin b)) ≃L[ℝ] EuclideanSpace ℝ (Fin (a + b)) :=
  LinearEquiv.toContinuousLinearEquiv
    ⟨⟨⟨eucJoin a b, eucJoin_add a b⟩, eucJoin_smul a b⟩, fun w => (eucFst a b w, eucSnd a b w),
      fun u => Prod.ext (eucFst_join a b u) (eucSnd_join a b u), eucJoin_split a b⟩

noncomputable def eucFstCLM (a b : ℕ) : EuclideanSpace ℝ (Fin (a + b)) →L[ℝ]
    EuclideanSpace ℝ (Fin a) :=
  (ContinuousLinearMap.fst ℝ _ _).comp (eucJoinCLE a b).symm.toContinuousLinearMap

noncomputable def eucSndCLM (a b : ℕ) : EuclideanSpace ℝ (Fin (a + b)) →L[ℝ]
    EuclideanSpace ℝ (Fin b) :=
  (ContinuousLinearMap.snd ℝ _ _).comp (eucJoinCLE a b).symm.toContinuousLinearMap

def RiemProd (M₁ M₂ : Type*) : Type _ := WithLp 2 (M₁ × M₂)

def riemFst {X Y : Type*} (p : RiemProd X Y) : X := p.ofLp.1

def riemSnd {X Y : Type*} (p : RiemProd X Y) : Y := p.ofLp.2

instance instTopologicalSpaceRiemProd (M₁ M₂ : Type*) [TopologicalSpace M₁] [TopologicalSpace M₂] :
    TopologicalSpace (RiemProd M₁ M₂) := inferInstanceAs (TopologicalSpace (WithLp 2 (M₁ × M₂)))

noncomputable instance instMetricSpaceRiemProd (M₁ M₂ : Type*) [MetricSpace M₁] [MetricSpace M₂] :
    MetricSpace (RiemProd M₁ M₂) := inferInstanceAs (MetricSpace (WithLp 2 (M₁ × M₂)))

def riemProdHomeo (X Y : Type*) [TopologicalSpace X] [TopologicalSpace Y] : RiemProd X Y ≃ₜ X × Y :=
  ⟨⟨WithLp.ofLp, WithLp.toLp 2, fun _ => rfl, fun _ => rfl⟩,
    WithLp.prod_continuous_ofLp 2 X Y, WithLp.prod_continuous_toLp 2 X Y⟩

instance instT2SpaceRiemProd (M₁ M₂ : Type*) [TopologicalSpace M₁] [TopologicalSpace M₂]
    [T2Space M₁] [T2Space M₂] : T2Space (RiemProd M₁ M₂) :=
  Topology.IsEmbedding.t2Space (riemProdHomeo M₁ M₂).isEmbedding

instance instCompactSpaceRiemProd (M₁ M₂ : Type*) [TopologicalSpace M₁] [TopologicalSpace M₂]
    [CompactSpace M₁] [CompactSpace M₂] : CompactSpace (RiemProd M₁ M₂) :=
  (riemProdHomeo M₁ M₂).symm.compactSpace

instance instConnectedSpaceRiemProd (M₁ M₂ : Type*) [TopologicalSpace M₁] [TopologicalSpace M₂]
    [ConnectedSpace M₁] [ConnectedSpace M₂] : ConnectedSpace (RiemProd M₁ M₂) :=
  (riemProdHomeo M₁ M₂).symm.surjective.connectedSpace (riemProdHomeo M₁ M₂).symm.continuous

instance instSecondCountableRiemProd (M₁ M₂ : Type*) [TopologicalSpace M₁] [TopologicalSpace M₂]
    [SecondCountableTopology M₁] [SecondCountableTopology M₂] :
    SecondCountableTopology (RiemProd M₁ M₂) := (riemProdHomeo M₁ M₂).secondCountableTopology

lemma riemProd_simplyConnected (M₁ M₂ : Type*) [TopologicalSpace M₁] [TopologicalSpace M₂]
    [SimplyConnectedSpace M₁] [SimplyConnectedSpace M₂] :
    SimplyConnectedSpace (RiemProd M₁ M₂) := by
  sorry

instance instSimplyConnectedRiemProd (M₁ M₂ : Type*) [TopologicalSpace M₁] [TopologicalSpace M₂]
    [SimplyConnectedSpace M₁] [SimplyConnectedSpace M₂] :
    SimplyConnectedSpace (RiemProd M₁ M₂) := riemProd_simplyConnected M₁ M₂

instance instMeasurableSpaceRiemProd (M₁ M₂ : Type*) [MeasurableSpace M₁] [MeasurableSpace M₂] :
    MeasurableSpace (RiemProd M₁ M₂) :=
  MeasurableSpace.comap (WithLp.ofLp : RiemProd M₁ M₂ → M₁ × M₂) inferInstance

lemma riemProd_borel_eq (M₁ M₂ : Type*) [TopologicalSpace M₁] [TopologicalSpace M₂]
    [SecondCountableTopology M₁] [SecondCountableTopology M₂]
    [MeasurableSpace M₁] [MeasurableSpace M₂] [BorelSpace M₁] [BorelSpace M₂] :
    instMeasurableSpaceRiemProd M₁ M₂ = borel (RiemProd M₁ M₂) := by
  sorry

instance instBorelSpaceRiemProd (M₁ M₂ : Type*) [TopologicalSpace M₁] [TopologicalSpace M₂]
    [SecondCountableTopology M₁] [SecondCountableTopology M₂]
    [MeasurableSpace M₁] [MeasurableSpace M₂] [BorelSpace M₁] [BorelSpace M₂] :
    BorelSpace (RiemProd M₁ M₂) := ⟨riemProd_borel_eq M₁ M₂⟩

noncomputable def prodChart {n₁ n₂ : ℕ} {M₁ M₂ : Type*}
    [TopologicalSpace M₁] [TopologicalSpace M₂]
    (e₁ : OpenPartialHomeomorph M₁ (EuclideanSpace ℝ (Fin n₁)))
    (e₂ : OpenPartialHomeomorph M₂ (EuclideanSpace ℝ (Fin n₂))) :
    OpenPartialHomeomorph (RiemProd M₁ M₂) (EuclideanSpace ℝ (Fin (n₁ + n₂))) :=
  (riemProdHomeo M₁ M₂).toOpenPartialHomeomorph.trans
    ((e₁.prod e₂).trans (eucJoinCLE n₁ n₂).toHomeomorph.toOpenPartialHomeomorph)

section RiemProdGeometry

variable {n₁ n₂ : ℕ} {M₁ M₂ : Type*} [TopologicalSpace M₁] [TopologicalSpace M₂]
  [ChartedSpace (EuclideanSpace ℝ (Fin n₁)) M₁] [ChartedSpace (EuclideanSpace ℝ (Fin n₂)) M₂]

noncomputable instance instChartedSpaceRiemProd :
    ChartedSpace (EuclideanSpace ℝ (Fin (n₁ + n₂))) (RiemProd M₁ M₂) where
  atlas := {e | ∃ e₁ ∈ atlas (EuclideanSpace ℝ (Fin n₁)) M₁,
      ∃ e₂ ∈ atlas (EuclideanSpace ℝ (Fin n₂)) M₂, e = prodChart e₁ e₂}
  chartAt p := prodChart (chartAt (EuclideanSpace ℝ (Fin n₁)) (riemFst p))
    (chartAt (EuclideanSpace ℝ (Fin n₂)) (riemSnd p))
  mem_chart_source _ := ⟨trivial, ⟨mem_chart_source _ _, mem_chart_source _ _⟩, trivial⟩
  chart_mem_atlas _ := ⟨_, chart_mem_atlas _ _, _, chart_mem_atlas _ _, rfl⟩

lemma riemProd_isManifold [IsManifold (𝓡 n₁) ∞ M₁] [IsManifold (𝓡 n₂) ∞ M₂] :
    IsManifold (𝓡 (n₁ + n₂)) ∞ (RiemProd M₁ M₂) := by
  sorry

instance instIsManifoldRiemProd [IsManifold (𝓡 n₁) ∞ M₁] [IsManifold (𝓡 n₂) ∞ M₂] :
    IsManifold (𝓡 (n₁ + n₂)) ∞ (RiemProd M₁ M₂) := riemProd_isManifold

noncomputable def prodInnerCLM [RiemannianBundle (TangentSpace (𝓡 n₁) : M₁ → Type _)]
    [RiemannianBundle (TangentSpace (𝓡 n₂) : M₂ → Type _)] (p : RiemProd M₁ M₂) :
    TangentSpace (𝓡 (n₁ + n₂)) p →L[ℝ] TangentSpace (𝓡 (n₁ + n₂)) p →L[ℝ] ℝ :=
  (((innerSL ℝ : TangentSpace (𝓡 n₁) (riemFst p) →L[ℝ] TangentSpace (𝓡 n₁) (riemFst p) →L[ℝ] ℝ).comp
      (eucFstCLM n₁ n₂)).flip.comp (eucFstCLM n₁ n₂)).flip +
  (((innerSL ℝ : TangentSpace (𝓡 n₂) (riemSnd p) →L[ℝ] TangentSpace (𝓡 n₂) (riemSnd p) →L[ℝ] ℝ).comp
      (eucSndCLM n₁ n₂)).flip.comp (eucSndCLM n₁ n₂)).flip

lemma prodMetric_symm [RiemannianBundle (TangentSpace (𝓡 n₁) : M₁ → Type _)]
    [RiemannianBundle (TangentSpace (𝓡 n₂) : M₂ → Type _)]
    (p : RiemProd M₁ M₂) (v w : TangentSpace (𝓡 (n₁ + n₂)) p) :
    prodInnerCLM p v w = prodInnerCLM p w v := by
  sorry

lemma prodMetric_pos [RiemannianBundle (TangentSpace (𝓡 n₁) : M₁ → Type _)]
    [RiemannianBundle (TangentSpace (𝓡 n₂) : M₂ → Type _)]
    (p : RiemProd M₁ M₂) (v : TangentSpace (𝓡 (n₁ + n₂)) p) (hv : v ≠ 0) :
    0 < prodInnerCLM p v v := by
  sorry

lemma prodMetric_smooth [IsManifold (𝓡 n₁) ∞ M₁] [IsManifold (𝓡 n₂) ∞ M₂]
    [RiemannianBundle (TangentSpace (𝓡 n₁) : M₁ → Type _)]
    [RiemannianBundle (TangentSpace (𝓡 n₂) : M₂ → Type _)]
    [h1 : IsContMDiffRiemannianBundle (𝓡 n₁) ∞ (EuclideanSpace ℝ (Fin n₁))
      (TangentSpace (𝓡 n₁) : M₁ → Type _)]
    [h2 : IsContMDiffRiemannianBundle (𝓡 n₂) ∞ (EuclideanSpace ℝ (Fin n₂)) (TangentSpace (𝓡 n₂) : M₂
      → Type _)] : ContMDiff (𝓡 (n₁ + n₂)) ((𝓡 (n₁ + n₂)).prod 𝓘(ℝ, EuclideanSpace ℝ (Fin (n₁ + n₂))
      →L[ℝ] EuclideanSpace ℝ (Fin (n₁ + n₂)) →L[ℝ] ℝ)) ∞ fun p : RiemProd M₁ M₂ => TotalSpace.mk'
      (EuclideanSpace ℝ (Fin (n₁ + n₂)) →L[ℝ] EuclideanSpace ℝ (Fin (n₁ + n₂)) →L[ℝ] ℝ) p
        (prodInnerCLM (n₁ := n₁) (n₂ := n₂) p) := by
  sorry

noncomputable def riemProdMetric [IsManifold (𝓡 n₁) ∞ M₁] [IsManifold (𝓡 n₂) ∞ M₂]
    [RiemannianBundle (TangentSpace (𝓡 n₁) : M₁ → Type _)]
    [RiemannianBundle (TangentSpace (𝓡 n₂) : M₂ → Type _)]
    [IsContMDiffRiemannianBundle (𝓡 n₁) ∞ (EuclideanSpace ℝ (Fin n₁))
      (TangentSpace (𝓡 n₁) : M₁ → Type _)]
    [IsContMDiffRiemannianBundle (𝓡 n₂) ∞ (EuclideanSpace ℝ (Fin n₂))
      (TangentSpace (𝓡 n₂) : M₂ → Type _)] :
    ContMDiffRiemannianMetric (𝓡 (n₁ + n₂)) ∞ (EuclideanSpace ℝ (Fin (n₁ + n₂)))
      (TangentSpace (𝓡 (n₁ + n₂)) : RiemProd M₁ M₂ → Type _) where
  inner := prodInnerCLM
  symm := prodMetric_symm
  pos := prodMetric_pos
  isVonNBounded p := posDef_isVonNBounded (prodMetric_pos p)
  contMDiff := prodMetric_smooth

noncomputable instance instRiemannianBundleRiemProd
    [IsManifold (𝓡 n₁) ∞ M₁] [IsManifold (𝓡 n₂) ∞ M₂]
    [RiemannianBundle (TangentSpace (𝓡 n₁) : M₁ → Type _)]
    [RiemannianBundle (TangentSpace (𝓡 n₂) : M₂ → Type _)]
    [IsContMDiffRiemannianBundle (𝓡 n₁) ∞ (EuclideanSpace ℝ (Fin n₁))
      (TangentSpace (𝓡 n₁) : M₁ → Type _)]
    [IsContMDiffRiemannianBundle (𝓡 n₂) ∞ (EuclideanSpace ℝ (Fin n₂))
      (TangentSpace (𝓡 n₂) : M₂ → Type _)] :
    RiemannianBundle (TangentSpace (𝓡 (n₁ + n₂)) : RiemProd M₁ M₂ → Type _) :=
  ⟨(riemProdMetric (M₁ := M₁) (M₂ := M₂)).toRiemannianMetric⟩

instance instIsContMDiffRiemannianRiemProd [IsManifold (𝓡 n₁) ∞ M₁] [IsManifold (𝓡 n₂) ∞ M₂]
    [RiemannianBundle (TangentSpace (𝓡 n₁) : M₁ → Type _)]
    [RiemannianBundle (TangentSpace (𝓡 n₂) : M₂ → Type _)]
    [IsContMDiffRiemannianBundle (𝓡 n₁) ∞ (EuclideanSpace ℝ (Fin n₁))
      (TangentSpace (𝓡 n₁) : M₁ → Type _)]
    [IsContMDiffRiemannianBundle (𝓡 n₂) ∞ (EuclideanSpace ℝ (Fin n₂))
      (TangentSpace (𝓡 n₂) : M₂ → Type _)] :
    IsContMDiffRiemannianBundle (𝓡 (n₁ + n₂)) ∞ (EuclideanSpace ℝ (Fin (n₁ + n₂)))
      (TangentSpace (𝓡 (n₁ + n₂)) : RiemProd M₁ M₂ → Type _) :=
  ⟨(riemProdMetric (M₁ := M₁) (M₂ := M₂)).inner,
   (riemProdMetric (M₁ := M₁) (M₂ := M₂)).contMDiff, fun _ _ _ => rfl⟩

instance instIsContinuousRiemannianRiemProd [IsManifold (𝓡 n₁) ∞ M₁] [IsManifold (𝓡 n₂) ∞ M₂]
    [RiemannianBundle (TangentSpace (𝓡 n₁) : M₁ → Type _)]
    [RiemannianBundle (TangentSpace (𝓡 n₂) : M₂ → Type _)]
    [IsContMDiffRiemannianBundle (𝓡 n₁) ∞ (EuclideanSpace ℝ (Fin n₁))
      (TangentSpace (𝓡 n₁) : M₁ → Type _)]
    [IsContMDiffRiemannianBundle (𝓡 n₂) ∞ (EuclideanSpace ℝ (Fin n₂))
      (TangentSpace (𝓡 n₂) : M₂ → Type _)] :
    IsContinuousRiemannianBundle (EuclideanSpace ℝ (Fin (n₁ + n₂)))
      (TangentSpace (𝓡 (n₁ + n₂)) : RiemProd M₁ M₂ → Type _) :=
  ⟨(riemProdMetric (M₁ := M₁) (M₂ := M₂)).inner,
   (riemProdMetric (M₁ := M₁) (M₂ := M₂)).contMDiff.continuous, fun _ _ _ => rfl⟩

end RiemProdGeometry

def HasMinGeodesics (n : ℕ) (M : Type*) [MetricSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin n)) M]
    [RiemannianBundle (TangentSpace (𝓡 n) : M → Type _)] : Prop :=
  ∀ p q : M, ∃ γ : ℝ → M, ContMDiff 𝓘(ℝ, ℝ) (𝓡 n) ∞ γ ∧ γ 0 = p ∧ γ 1 = q ∧
    ∀ t : ℝ, ‖mfderiv 𝓘(ℝ, ℝ) (𝓡 n) γ t (1 : ℝ)‖ = dist p q

theorem riemProd_metric_and_diam {n₁ n₂ : ℕ} (M₁ M₂ : Type*)
    [MetricSpace M₁] [MetricSpace M₂] [CompactSpace M₁] [CompactSpace M₂] [Nonempty M₁]
    [Nonempty M₂] [ChartedSpace (EuclideanSpace ℝ (Fin n₁)) M₁]
    [ChartedSpace (EuclideanSpace ℝ (Fin n₂)) M₂] [IsManifold (𝓡 n₁) ∞ M₁] [IsManifold (𝓡 n₂) ∞ M₂]
    [RiemannianBundle (TangentSpace (𝓡 n₁) : M₁ → Type _)]
    [RiemannianBundle (TangentSpace (𝓡 n₂) : M₂ → Type _)]
    [IsContMDiffRiemannianBundle (𝓡 n₁) ∞ (EuclideanSpace ℝ (Fin n₁))
      (TangentSpace (𝓡 n₁) : M₁ → Type _)]
    [IsContMDiffRiemannianBundle (𝓡 n₂) ∞ (EuclideanSpace ℝ (Fin n₂))
      (TangentSpace (𝓡 n₂) : M₂ → Type _)]
    [IsRiemannianManifold (𝓡 n₁) M₁] [IsRiemannianManifold (𝓡 n₂) M₂]
    (hg₁ : HasMinGeodesics n₁ M₁) (hg₂ : HasMinGeodesics n₂ M₂) :
    IsRiemannianManifold (𝓡 (n₁ + n₂)) (RiemProd M₁ M₂) ∧
      HasMinGeodesics (n₁ + n₂) (RiemProd M₁ M₂) ∧ Metric.diam (univ : Set (RiemProd M₁ M₂)) =
        Real.sqrt (Metric.diam (univ : Set M₁) ^ 2 + Metric.diam (univ : Set M₂) ^ 2) := by
  sorry

theorem riemProd_ambientGauss {n₁ n₂ N₁ N₂ : ℕ} (M₁ M₂ : Type*)
    [TopologicalSpace M₁] [TopologicalSpace M₂] [T2Space M₁] [T2Space M₂]
    [ChartedSpace (EuclideanSpace ℝ (Fin n₁)) M₁] [ChartedSpace (EuclideanSpace ℝ (Fin n₂)) M₂]
    [IsManifold (𝓡 n₁) ∞ M₁] [IsManifold (𝓡 n₂) ∞ M₂]
    [RiemannianBundle (TangentSpace (𝓡 n₁) : M₁ → Type _)]
    [RiemannianBundle (TangentSpace (𝓡 n₂) : M₂ → Type _)]
    [IsContMDiffRiemannianBundle (𝓡 n₁) ∞ (EuclideanSpace ℝ (Fin n₁))
      (TangentSpace (𝓡 n₁) : M₁ → Type _)]
    [IsContMDiffRiemannianBundle (𝓡 n₂) ∞ (EuclideanSpace ℝ (Fin n₂))
      (TangentSpace (𝓡 n₂) : M₂ → Type _)] {a₁ b₁ s₁ a₂ b₂ s₂ : ℝ}
    (h₁ : HasAmbientGauss n₁ N₁ M₁ a₁ b₁ s₁) (h₂ : HasAmbientGauss n₂ N₂ M₂ a₂ b₂ s₂) :
    HasAmbientGauss (n₁ + n₂) (N₁ + N₂) (RiemProd M₁ M₂) (min a₁ a₂) (max b₁ b₂) (s₁ + s₂) := by
  sorry

theorem riemProd_volume {n₁ n₂ : ℕ} (M₁ M₂ : Type*)
    [TopologicalSpace M₁] [TopologicalSpace M₂] [T2Space M₁] [T2Space M₂]
    [SecondCountableTopology M₁] [SecondCountableTopology M₂] [CompactSpace M₁] [CompactSpace M₂]
    [MeasurableSpace M₁] [MeasurableSpace M₂] [BorelSpace M₁] [BorelSpace M₂]
    [ChartedSpace (EuclideanSpace ℝ (Fin n₁)) M₁] [ChartedSpace (EuclideanSpace ℝ (Fin n₂)) M₂]
    [IsManifold (𝓡 n₁) ∞ M₁] [IsManifold (𝓡 n₂) ∞ M₂]
    [RiemannianBundle (TangentSpace (𝓡 n₁) : M₁ → Type _)]
    [RiemannianBundle (TangentSpace (𝓡 n₂) : M₂ → Type _)]
    [IsContMDiffRiemannianBundle (𝓡 n₁) ∞ (EuclideanSpace ℝ (Fin n₁))
      (TangentSpace (𝓡 n₁) : M₁ → Type _)]
    [IsContMDiffRiemannianBundle (𝓡 n₂) ∞ (EuclideanSpace ℝ (Fin n₂))
      (TangentSpace (𝓡 n₂) : M₂ → Type _)]
    {μ₁ : Measure M₁} {μ₂ : Measure M₂} [IsFiniteMeasure μ₁] [IsFiniteMeasure μ₂]
    (hμ₁ : IsRiemannianVolume n₁ M₁ μ₁) (hμ₂ : IsRiemannianVolume n₂ M₂ μ₂) :
    let μ : Measure (RiemProd M₁ M₂) := (μ₁.prod μ₂).map (riemProdHomeo M₁ M₂).symm
    IsFiniteMeasure μ ∧ IsRiemannianVolume (n₁ + n₂) (RiemProd M₁ M₂) μ ∧
      (μ univ).toReal = (μ₁ univ).toReal * (μ₂ univ).toReal := by
  sorry

def RealizesClosedRiem (n : ℕ) (sc : Prop) (d a b s₀ V : ℝ) : Prop :=
  ∃ (N : ℕ) (M : Type) (_ : MetricSpace M) (_ : CompactSpace M) (_ : ConnectedSpace M) (_ :
    SecondCountableTopology M) (_ : MeasurableSpace M) (_ : BorelSpace M) (_ : ChartedSpace
    (EuclideanSpace ℝ (Fin n)) M) (_ : IsManifold (𝓡 n) ∞ M) (_ : RiemannianBundle (TangentSpace (𝓡
    n) : M → Type _)) (_ : IsContMDiffRiemannianBundle (𝓡 n) ∞ (EuclideanSpace ℝ (Fin n))
    (TangentSpace (𝓡 n) : M → Type _)) (_ : IsRiemannianManifold (𝓡 n) M) (μ : Measure M) (_ :
    IsFiniteMeasure μ), (sc → SimplyConnectedSpace M) ∧ HasMinGeodesics n M ∧ Metric.diam (univ :
    Set M) = d ∧ HasAmbientGauss n N M a b s₀ ∧ HasCurvatureRegime n M a b s₀ ∧ IsRiemannianVolume n
    M μ ∧ (μ univ).toReal = V

lemma realizesClosedRiem_cast {n₁ n₂ : ℕ} (hn : n₁ = n₂) {sc : Prop} {d a b s₀ V : ℝ}
    (h : RealizesClosedRiem n₁ sc d a b s₀ V) : RealizesClosedRiem n₂ sc d a b s₀ V := by
  sorry

lemma realizesClosedRiem_sphere (m : ℕ) (hm : 1 ≤ m) {r : ℝ} (hr : 0 < r) :
    RealizesClosedRiem m (2 ≤ m) (Real.pi * r)
      (((m : ℝ) - 1) / r ^ 2) (((m : ℝ) - 1) / r ^ 2) ((m : ℝ) * ((m : ℝ) - 1) / r ^ 2)
      (r ^ m * unitSphereVolume m) := by
  sorry

lemma realizesClosedRiem_torus (k : ℕ)
    (B : EuclideanSpace ℝ (Fin k) ≃L[ℝ] EuclideanSpace ℝ (Fin k)) :
    RealizesClosedRiem k False (latticeCoveringRadius k B) 0 0 0 (latticeCovolume k B) := by
  sorry

lemma realizesClosedRiem_prod {n₁ n₂ : ℕ} {sc₁ sc₂ : Prop}
    {d₁ a₁ b₁ s₁ V₁ d₂ a₂ b₂ s₂ V₂ : ℝ} (h₁ : RealizesClosedRiem n₁ sc₁ d₁ a₁ b₁ s₁ V₁)
    (h₂ : RealizesClosedRiem n₂ sc₂ d₂ a₂ b₂ s₂ V₂) :
    RealizesClosedRiem (n₁ + n₂) (sc₁ ∧ sc₂) (Real.sqrt (d₁ ^ 2 + d₂ ^ 2))
      (min a₁ a₂) (max b₁ b₂) (s₁ + s₂) (V₁ * V₂) := by
  sorry

noncomputable def rectSphereTorusVol (n : ℕ) : ℝ :=
  8 * Real.pi / ((n : ℝ) * ((n : ℝ) - 1)) *
    (2 * Real.pi * Real.sqrt ((1 - 2 / ((n : ℝ) * ((n : ℝ) - 1))) / ((n : ℝ) - 2))) ^ (n - 2)

noncomputable def permSphereTorusVol (n : ℕ) : ℝ :=
  8 * Real.pi / ((n : ℝ) * ((n : ℝ) - 1)) *
    (Real.pi * Real.sqrt ((1 - 2 / ((n : ℝ) * ((n : ℝ) - 1))) *
      (12 * ((n : ℝ) - 1)) / (((n : ℝ) - 2) * (n : ℝ)))) ^ (n - 2) /
    Real.sqrt ((n : ℝ) - 1)

open Real in
theorem sphereLattice_covering_law (n : ℕ) (hn : 3 ≤ n)
    (B : EuclideanSpace ℝ (Fin (n - 2)) ≃L[ℝ] EuclideanSpace ℝ (Fin (n - 2))) :
    let r2 : ℝ := 2 / ((n : ℝ) * ((n : ℝ) - 1))
    let V : ℝ := 8 * Real.pi / ((n : ℝ) * ((n : ℝ) - 1)) *
        (Real.sqrt (1 - r2)) ^ (n - 2) * unitBallVolume (n - 2) * Real.pi ^ (n - 2) /
        latticeCoveringDensity (n - 2) B
    (∀ d : ℝ, Real.pi * Real.sqrt r2 < d →
      RealizesClosedRiem n False d 0 ((n : ℝ) * ((n : ℝ) - 1) / 2)
        ((n : ℝ) * ((n : ℝ) - 1))
        (8 * Real.pi / ((n : ℝ) * ((n : ℝ) - 1)) *
          (Real.sqrt (d ^ 2 - Real.pi ^ 2 * r2)) ^ (n - 2) *
          unitBallVolume (n - 2) / latticeCoveringDensity (n - 2) B)) ∧
    RealizesClosedRiem n False Real.pi 0 ((n : ℝ) * ((n : ℝ) - 1) / 2)
      ((n : ℝ) * ((n : ℝ) - 1)) V ∧
    V = 4 / (Real.pi ^ 2 * ((n : ℝ) - 1)) * (Real.sqrt (1 - r2)) ^ (n - 2) *
      (unitBallVolume n * Real.pi ^ n) / latticeCoveringDensity (n - 2) B ∧
    (∀ η : ℝ, 0 < η → η < 1 →
      RealizesClosedRiem n False ((1 - η) * Real.pi) 0
        ((n : ℝ) * ((n : ℝ) - 1) / (2 * (1 - η) ^ 2))
        ((n : ℝ) * ((n : ℝ) - 1) / (1 - η) ^ 2)
        ((1 - η) ^ n * V)) := by
  sorry

open Real in
theorem mathoverflow_314701_dim3_explicit :
    RealizesClosedRiem 3 False Real.pi 0 3 6 (8 * Real.sqrt 6 / 9 * Real.pi ^ 2) ∧
    rectSphereTorusVol 3 = 8 * Real.sqrt 6 / 9 * Real.pi ^ 2 ∧
    unitSphereVolume 3 = 2 * Real.pi ^ 2 ∧
    unitSphereVolume 3 < 8 * Real.sqrt 6 / 9 * Real.pi ^ 2 ∧
    (8 * Real.sqrt 6 / 9 * Real.pi ^ 2) / unitSphereVolume 3 = 4 * Real.sqrt 6 / 9 := by
  sorry

open Real in
theorem orthogonal_sphereTorus_sharp_rate :
    (∀ n : ℕ, 3 ≤ n →
      RealizesClosedRiem n False Real.pi 0 ((n : ℝ) * ((n : ℝ) - 1) / 2)
        ((n : ℝ) * ((n : ℝ) - 1)) (rectSphereTorusVol n) ∧
      unitSphereVolume n < rectSphereTorusVol n) ∧
    Tendsto (fun n : ℕ => (rectSphereTorusVol n / unitSphereVolume n) ^ (1 / (n : ℝ)))
      atTop (nhds (Real.sqrt (2 * Real.pi / Real.exp 1))) := by
  sorry

open Real in
theorem permutohedral_manifold_amplification :
    (∀ n : ℕ, 3 ≤ n →
      RealizesClosedRiem n False Real.pi 0 ((n : ℝ) * ((n : ℝ) - 1) / 2)
        ((n : ℝ) * ((n : ℝ) - 1)) (permSphereTorusVol n) ∧
      unitSphereVolume n < permSphereTorusVol n) ∧
    permSphereTorusVol 3 = rectSphereTorusVol 3 ∧
    (∀ n : ℕ, 4 ≤ n → rectSphereTorusVol n < permSphereTorusVol n) ∧
    Tendsto (fun n : ℕ => (permSphereTorusVol n / unitSphereVolume n) ^ (1 / (n : ℝ)))
      atTop (nhds (Real.sqrt (6 * Real.pi / Real.exp 1))) := by
  sorry

theorem mathoverflow_314701_strict (n : ℕ) (hn : 3 ≤ n) :
    ∃ (M : Type) (_ : MetricSpace M)
      (_ : ChartedSpace (EuclideanSpace ℝ (Fin n)) M)
      (_ : IsManifold (𝓡 n) ∞ M)
      (_ : CompactSpace M) (_ : ConnectedSpace M) (_ : SecondCountableTopology M)
      (_ : RiemannianBundle (TangentSpace (𝓡 n) : M → Type _))
      (_ : IsContMDiffRiemannianBundle (𝓡 n) ∞ (EuclideanSpace ℝ (Fin n))
        (TangentSpace (𝓡 n) : M → Type _))
      (_ : IsRiemannianManifold (𝓡 n) M)
      (_ : MeasurableSpace M) (_ : BorelSpace M)
      (μ : Measure M) (_ : IsFiniteMeasure μ) (s₁ : ℝ),
      IsRiemannianVolume n M μ ∧
      Metric.diam (Set.univ : Set M) < Real.pi ∧
      (n : ℝ) * ((n : ℝ) - 1) < s₁ ∧
      HasCurvatureRegime n M 0 (s₁ / 2) s₁ ∧
      HasNonnegRicciAndScalarAtLeast n M ((n : ℝ) * ((n : ℝ) - 1)) ∧
      unitSphereVolume n < (μ Set.univ).toReal := by
  sorry

theorem mathoverflow_314701 (n : ℕ) (hn : 3 ≤ n) :
    ∃ (M : Type) (_ : MetricSpace M)
      (_ : ChartedSpace (EuclideanSpace ℝ (Fin n)) M)
      (_ : IsManifold (𝓡 n) ∞ M)
      (_ : CompactSpace M) (_ : ConnectedSpace M)
      (_ : RiemannianBundle (TangentSpace (𝓡 n) : M → Type _))
      (_ : IsContMDiffRiemannianBundle (𝓡 n) ∞ (EuclideanSpace ℝ (Fin n))
        (TangentSpace (𝓡 n) : M → Type _))
      (_ : IsRiemannianManifold (𝓡 n) M)
      (_ : MeasurableSpace M) (_ : BorelSpace M)
      (μ : Measure M),
      IsRiemannianVolume n M μ ∧
      Metric.diam (Set.univ : Set M) ≤ Real.pi ∧
      HasNonnegRicciAndScalarAtLeast n M ((n : ℝ) * ((n : ℝ) - 1)) ∧
      unitSphereVolume n < (μ Set.univ).toReal := by
  sorry

noncomputable def twoSphereOptX (p q : ℕ) : ℝ :=
  ((p : ℝ) * ((p : ℝ) + (q : ℝ) - 1) +
    Real.sqrt ((p : ℝ) * (q : ℝ) * ((p : ℝ) + (q : ℝ) - 1))) /
  (((p : ℝ) + (q : ℝ)) * ((p : ℝ) + (q : ℝ) - 1))

noncomputable def twoSphereOptY (p q : ℕ) : ℝ := 1 - twoSphereOptX p q

noncomputable def twoSphereOptRatio (p q : ℕ) : ℝ :=
  (Real.sqrt (twoSphereOptX p q)) ^ p * (Real.sqrt (twoSphereOptY p q)) ^ q *
    unitSphereVolume p * unitSphereVolume q / unitSphereVolume (p + q)

noncomputable def multiSphereTowerVol (n : ℕ) : ℝ :=
  let r2 : ℝ := 2 / ((n : ℝ) * ((n : ℝ) - 1))
  let k : ℕ := n / 2
  let u : ℝ := (1 - r2) / ((k : ℝ) - 1)
  if n % 2 = 0 then
    8 * Real.pi / ((n : ℝ) * ((n : ℝ) - 1)) * (4 * Real.pi * u) ^ (k - 1)
  else
    8 * Real.pi / ((n : ℝ) * ((n : ℝ) - 1)) * (4 * Real.pi * u) ^ (k - 2) *
      (2 * Real.pi ^ 2 * (Real.sqrt u) ^ 3)

open Real in
theorem roundSphere_product_low_dim_rigidity :
    (∀ (L : List (ℕ × ℝ)), L ≠ [] → (∀ x ∈ L, 2 ≤ x.1 ∧ 0 < x.2) →
      let n := (L.map Prod.fst).sum
      2 ≤ n → n ≤ 4 →
      (L.map fun x => x.2 ^ 2).sum ≤ 1 →
      (n : ℝ) * ((n : ℝ) - 1) ≤ (L.map fun x => (x.1 : ℝ) * ((x.1 : ℝ) - 1) / x.2 ^ 2).sum →
      (L.map fun x => x.2 ^ x.1 * unitSphereVolume x.1).prod ≤ unitSphereVolume n ∧
      (2 ≤ L.length →
        ((L.map fun x => x.2 ^ x.1 * unitSphereVolume x.1).prod = unitSphereVolume n ↔
          ∃ r₁ r₂ : ℝ, L = [(2, r₁), (2, r₂)] ∧ r₁ ^ 2 + r₂ ^ 2 = 1 ∧
            (r₁ ^ 2 = (3 + Real.sqrt 3) / 6 ∨ r₁ ^ 2 = (3 - Real.sqrt 3) / 6)))) ∧
    RealizesClosedRiem 4 True Real.pi (3 - Real.sqrt 3) (3 + Real.sqrt 3) 12
      (unitSphereVolume 4) := by
  sorry

open Real in
theorem twoSphere_product_dichotomy :
    (∀ p q : ℕ, 2 ≤ p → p ≤ q →
      0 < twoSphereOptX p q ∧ 0 < twoSphereOptY p q ∧
      twoSphereOptX p q + twoSphereOptY p q = 1 ∧
      (p : ℝ) * ((p : ℝ) - 1) / twoSphereOptX p q +
        (q : ℝ) * ((q : ℝ) - 1) / twoSphereOptY p q =
        ((p + q : ℕ) : ℝ) * (((p + q : ℕ) : ℝ) - 1) ∧
      twoSphereOptRatio p q < 3 / 2) ∧
    (∀ p q : ℕ, 2 ≤ p → p ≤ q → (p, q) ≠ (2, 2) →
      1 < twoSphereOptRatio p q ∧
      ∃ r_lo r_hi s₁ d V : ℝ,
        0 < r_lo ∧ d < Real.pi ∧
        ((p + q : ℕ) : ℝ) * (((p + q : ℕ) : ℝ) - 1) < s₁ ∧
        unitSphereVolume (p + q) < V ∧
        RealizesClosedRiem (p + q) True d r_lo r_hi s₁ V) ∧
    (RealizesClosedRiem 5 True Real.pi (3 / 2) 6 21 (16 / (9 * Real.sqrt 3) * Real.pi ^ 3) ∧
      unitSphereVolume 5 < 16 / (9 * Real.sqrt 3) * Real.pi ^ 3) ∧
    Tendsto (fun q : ℕ => twoSphereOptRatio 2 q) atTop
      (nhds (2 * (2 + Real.sqrt 2) * Real.exp (-(1 + 1 / Real.sqrt 2)))) := by
  sorry

open Real in
theorem multiSphere_simplyConnected_sharp_rate :
    (∀ n : ℕ, 5 ≤ n → ∃ r_lo r_hi s₁ : ℝ,
      0 < r_lo ∧ (n : ℝ) * ((n : ℝ) - 1) ≤ s₁ ∧
      RealizesClosedRiem n True Real.pi r_lo r_hi s₁ (multiSphereTowerVol n)) ∧
    Tendsto (fun n : ℕ => (multiSphereTowerVol n / unitSphereVolume n) ^ (1 / (n : ℝ)))
      atTop (nhds (2 / Real.sqrt (Real.exp 1))) ∧
    (∀ (L : List (ℕ × ℝ)) (α : ℝ), L ≠ [] → 0 < α →
      (∀ x ∈ L, 2 ≤ x.1 ∧ 0 < x.2) →
      (L.map fun x => x.2 ^ 2).sum ≤ α ^ 2 →
      let n := (L.map Prod.fst).sum
      (L.map fun x => x.2 ^ x.1 * unitSphereVolume x.1).prod ≤
        (Real.sqrt (8 * Real.pi * α ^ 2 / (n : ℝ))) ^ n) ∧
    (∀ η : ℝ, 0 < η → ∀ᶠ n : ℕ in atTop,
      ∀ L : List (ℕ × ℝ), L ≠ [] → (∀ x ∈ L, 2 ≤ x.1 ∧ 0 < x.2) →
        (L.map Prod.fst).sum = n → (L.map fun x => x.2 ^ 2).sum ≤ 1 →
        ((L.map fun x => x.2 ^ x.1 * unitSphereVolume x.1).prod / unitSphereVolume n) ^
          (1 / (n : ℝ)) ≤ 2 / Real.sqrt (Real.exp 1) + η) := by
  sorry

open Real in
theorem bray_threshold_einstein_pinching :
    (∀ n : ℕ, 5 ≤ n →
      ∃ r_lo r_hi s₁ d V : ℝ,
        (1 - 1 / Real.sqrt ((n : ℝ) - 1) - 1 / ((n : ℝ) - 1)) * ((n : ℝ) - 1) < r_lo ∧
        r_hi < (1 + 2 / Real.sqrt ((n : ℝ) - 1)) * ((n : ℝ) - 1) ∧
        d < Real.pi ∧
        (n : ℝ) * ((n : ℝ) - 1) < s₁ ∧
        unitSphereVolume n < V ∧
        RealizesClosedRiem n True d r_lo r_hi s₁ V) ∧
    (∀ ε : ℝ, 0 < ε → ∀ᶠ n : ℕ in atTop,
      ∃ r_lo r_hi s₁ d V : ℝ,
        (1 - ε) * ((n : ℝ) - 1) ≤ r_lo ∧ r_hi ≤ (1 + ε) * ((n : ℝ) - 1) ∧
        d < Real.pi ∧ (n : ℝ) * ((n : ℝ) - 1) < s₁ ∧ unitSphereVolume n < V ∧
        RealizesClosedRiem n True d r_lo r_hi s₁ V) ∧
    Tendsto (fun n : ℕ => twoSphereOptRatio (n / 2) (n - n / 2)) atTop
      (nhds (Real.sqrt 2 * Real.exp (-1 / 4))) := by
  sorry

noncomputable def minSphereLatticeDiam (n : ℕ) : ℝ :=
  Real.pi * Real.sqrt (2 / ((n : ℝ) * ((n : ℝ) - 1)))

open Real in
theorem arbitrary_diameter_permutohedral_and_optimality (n : ℕ) (hn : 3 ≤ n) :
    let Cperm : ℝ := 8 * Real.pi / ((n : ℝ) * ((n : ℝ) - 1)) *
      (Real.sqrt (12 * ((n : ℝ) - 1) / (((n : ℝ) - 2) * (n : ℝ)))) ^ (n - 2) /
      Real.sqrt ((n : ℝ) - 1)
    0 < Cperm ∧
    (∀ d : ℝ, minSphereLatticeDiam n < d →
      RealizesClosedRiem n False d 0 ((n : ℝ) * ((n : ℝ) - 1) / 2)
        ((n : ℝ) * ((n : ℝ) - 1))
        (Cperm * (Real.sqrt (d ^ 2 - (minSphereLatticeDiam n) ^ 2)) ^ (n - 2))) ∧
    Tendsto (fun d : ℝ =>
        Cperm * (Real.sqrt (d ^ 2 - (minSphereLatticeDiam n) ^ 2)) ^ (n - 2) / d ^ (n - 2))
      atTop (nhds Cperm) ∧
    (∀ (L : List (ℕ × ℝ)) (k : ℕ) (d μ : ℝ),
      L ≠ [] → (∀ x ∈ L, 2 ≤ x.1 ∧ 0 < x.2) → (L.map Prod.fst).sum + k = n →
      0 ≤ d → 0 ≤ μ → (1 ≤ k → 0 < μ) →
      Real.pi ^ 2 * (L.map fun x => x.2 ^ 2).sum + μ ^ 2 ≤ d ^ 2 →
      (L.map fun x => (x.1 : ℝ) * ((x.1 : ℝ) - 1) / x.2 ^ 2).sum = (n : ℝ) * ((n : ℝ) - 1) →
      minSphereLatticeDiam n < d ∧ k ≤ n - 2) ∧
    (∀ (r₁ d : ℝ) (B : EuclideanSpace ℝ (Fin (n - 2)) ≃L[ℝ] EuclideanSpace ℝ (Fin (n - 2))),
      0 < r₁ → Real.pi / Real.sqrt ((n : ℝ) - 1) ≤ d →
      Real.pi ^ 2 * r₁ ^ 2 + (latticeCoveringRadius (n - 2) B) ^ 2 ≤ d ^ 2 →
      (n : ℝ) * ((n : ℝ) - 1) ≤ 2 / r₁ ^ 2 →
      r₁ ^ 2 * unitSphereVolume 2 * latticeCovolume (n - 2) B ≤
        8 * Real.pi / ((n : ℝ) * ((n : ℝ) - 1)) *
          (unitBallVolume (n - 2) / latticeCoveringDensity (n - 2) B) *
          (Real.sqrt (d ^ 2 - (minSphereLatticeDiam n) ^ 2)) ^ (n - 2) ∧
      (r₁ ^ 2 * unitSphereVolume 2 * latticeCovolume (n - 2) B =
        8 * Real.pi / ((n : ℝ) * ((n : ℝ) - 1)) *
          (unitBallVolume (n - 2) / latticeCoveringDensity (n - 2) B) *
          (Real.sqrt (d ^ 2 - (minSphereLatticeDiam n) ^ 2)) ^ (n - 2) ↔
        r₁ = Real.sqrt (2 / ((n : ℝ) * ((n : ℝ) - 1))) ∧
        Real.pi ^ 2 * r₁ ^ 2 + (latticeCoveringRadius (n - 2) B) ^ 2 = d ^ 2)) := by
  sorry

open Real in
theorem subspherical_diameter_thresholds :
    (Real.sqrt (43 / 48 : ℝ) < 1 ∧
      ∀ d : ℝ, Real.sqrt (43 / 48 : ℝ) * Real.pi < d →
        ∃ V : ℝ, unitSphereVolume 3 < V ∧ RealizesClosedRiem 3 False d 0 3 6 V) ∧
    (Real.sqrt (Real.exp 1 / (6 * Real.pi)) < 1 ∧
      ∀ α : ℝ, Real.sqrt (Real.exp 1 / (6 * Real.pi)) < α → ∀ᶠ n : ℕ in atTop,
        ∃ V : ℝ, unitSphereVolume n < V ∧
          RealizesClosedRiem n False (α * Real.pi) 0
            ((n : ℝ) * ((n : ℝ) - 1) / 2) ((n : ℝ) * ((n : ℝ) - 1)) V) ∧
    (Real.sqrt (Real.exp 1) / 2 < 1 ∧
      (∀ α : ℝ, Real.sqrt (Real.exp 1) / 2 < α → ∀ᶠ n : ℕ in atTop,
        ∃ r_lo r_hi s₁ V : ℝ,
          0 < r_lo ∧ (n : ℝ) * ((n : ℝ) - 1) ≤ s₁ ∧ unitSphereVolume n < V ∧
          RealizesClosedRiem n True (α * Real.pi) r_lo r_hi s₁ V) ∧
      (∀ α : ℝ, 0 < α → α < Real.sqrt (Real.exp 1) / 2 → ∀ᶠ n : ℕ in atTop,
        ∀ L : List (ℕ × ℝ), L ≠ [] → (∀ x ∈ L, 2 ≤ x.1 ∧ 0 < x.2) →
          (L.map Prod.fst).sum = n → (L.map fun x => x.2 ^ 2).sum ≤ α ^ 2 →
          (L.map fun x => x.2 ^ x.1 * unitSphereVolume x.1).prod < unitSphereVolume n)) := by
  sorry

end Mathoverflow314701

end
