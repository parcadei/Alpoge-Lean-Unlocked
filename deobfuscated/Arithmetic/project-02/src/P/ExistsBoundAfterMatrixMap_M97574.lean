import P.EtaleSolution_M71087
import P.HeightSingletonLe_M82957
import P.ExistsNonzeroMaximalMinor_M40721
import P.AffineRatioCover_M17344
import P.SubmoduleBoundOfFiniteRingBounds_M14940
import P.ExistsAuxiliaryOfOrbitApproximation_M01556
import P.ComplexUniformization_M29780

section

open ExplicitBounds_1.is_arithmetic_subgroup ExplicitBounds_1.ArithmeticLinearAlgebra
namespace NumberFieldEmbeddings_1

open Matrix Height

def ArithmeticComplexityBounds (B : ℝ) (z : ℂ) : Prop :=
  ∃ (L : Type) (_ : Field L) (_ : NumberField L) (i : L →+* ℂ) (x : L),
  i x = z ∧ logHeight₁ x ≤ B * Module.finrank ℚ L

structure SeparatingFormFamily (g k : ℕ) (C : Type) [AddCommGroup C] (Γ : Subgroup (RingAut ℂ)) where
  Ω : Matrix (Fin g) (Fin g) ℂ
  map : period_coordinate_space (Fin g) →+ C
  action : Γ →* Module.End ℤ C
  exi_130 : is_period_matrix Ω
  ne_zero : k ≠ 0
  surjective : Function.Surjective map
  integral : ∀ a, map a = 0 → ∃ l, a = period_lattice_vector l
  exponent : ∀ l, map (k • period_lattice_vector l) = 0
  conjugate : ∀ σ : Γ, ∃ F, period_transformation_law Ω 1 F ∧
    (∀ l, map l = 0 → stable_of_integral_pairing 1 (16 • l) F = F) ∧ ∀ n : ℕ, n ≠ 0 →
    ∃ (U : period_coordinate_space (Fin g) →ₗ[ℝ] period_coordinate_space (Fin g)) (d : ℂ), ∀ a, map (n • a) = 0 →
      action σ (map a) = map (U a) ∧
      σ.1 (theta_value_1 Ω (4 • a)) = d * F (4 • U a) ∧
        ∀ b, map (n • b) = 0 → σ.1 (complex_phase (16 * real_pairing a b)) = complex_phase (16 * real_pairing
          (U a) (U b))

namespace SeparatingFormFamily

variable {g k : ℕ} {C : Type} [AddCommGroup C] {Γ : Subgroup (RingAut ℂ)} (X : SeparatingFormFamily g k C Γ)

def LatticeThetaFunction (F : period_coordinate_space (Fin g) → ℂ) : Prop :=
  period_transformation_law X.Ω 1 F ∧ ∀ l, X.map l = 0 → stable_of_integral_pairing 1 (16 • l) F = F

def mat_104 (σ : Γ) (F F' : period_coordinate_space (Fin g) → ℂ) : Prop :=
  ∀ (n : ℕ) a a', n ≠ 0 → X.map (n ^ 2 • a) = 0 →
  X.action σ (X.map a) = X.map a' → σ.1 (F ((16 * n) • a)) = F' ((16 * n) • a')

open Classical in
noncomputable def base_estimate_of_norm_transform (b : paired_residue_indices (Fin g) (16 * k)) : period_coordinate_space (Fin g) → ℂ :=
  if derivation_coordinate_condition X.map.ker ((16 : ℝ) • residue_period_coordinates b) then stable_of_integral_pairing 1 (residue_period_coordinates b)
    (theta_value_1 X.Ω) else 0

structure finite_lattice_configuration (M B : ℕ) (ω : ℂ) : Prop where
  low : ArithmeticComplexityBounds B ω
  orbit : (Set.range fun σ : Γ => σ.1 ω).encard ≤ B
  fixed : ∀ σ : Γ, σ.1 ω = ω → ∀ y, (16 * M) ^ 2 • y = 0 → X.action σ y = y

structure AlgebraicTorsionValues (M B : ℕ) (F : period_coordinate_space (Fin g) → ℂ) : Prop where
  is_algebraic_of_is_integral_adjoin : ∀ (n : ℕ) x, n ≠ 0 → X.map (n • x) = 0 → IsAlgebraic ℚ (F x)
  low : ∀ x, X.map (M • x) = 0 → ArithmeticComplexityBounds B (F x)

structure TranslationInvariantForms {ι : Type} (ψ : ι → period_coordinate_space (Fin g) → ℂ) : Prop where
  isTheta : ∀ i, X.LatticeThetaFunction (ψ i)
  form_transform_self : ∀ σ i, X.mat_104 σ (ψ i) (ψ i)
  integral_solution_of_inverse_matrices : ∀ b, X.base_estimate_of_norm_transform b ∈ Submodule.span ℂ (Set.range ψ)

structure IntegralProjectiveFamily {ι : Type} [Fintype ι] (ψ : ι → period_coordinate_space (Fin g) → ℂ) (f : (Fin g → ℂ) → ι → ℂ)
    (Λ : AddSubgroup (Fin g → ℂ)) : Prop where
  embeds : Pro_100 f Λ
  mem_iff : ∀ a, period_vector X.Ω a ∈ Λ ↔ X.map a = 0
  value : ∀ a, ∃ c : ℂ, c ≠ 0 ∧ f (period_vector X.Ω a) = c • fun i => ψ i (16 • a)

end SeparatingFormFamily

def Com_100.Isc_100 {K : faltings_data} {A : AbelianVariety_2 K} {e : base_field →+* ℂ} {g k : ℕ}
    (F : Com_100 A e g)
    (X : SeparatingFormFamily g k (integral_realization_type A (e.comp (algebraMap K base_field))) (fixing_subgroup (e '' K))) :
      Prop :=
  (∃ N : Matrix (Fin g) (Fin g) ℂ, N.det ≠ 0 ∧ ∀ a, X.map a = F.exp (N *ᵥ period_vector X.Ω a)) ∧
    ∀ σ P, (X.action σ P).point_morphism = CategoryTheory.CategoryStruct.comp
      (spec_map (σ.1 : ℂ →+* ℂ)) P.point_morphism

end NumberFieldEmbeddings_1

end

namespace NumberFieldEmbeddings_1

open Height Module

variable {B B' : ℝ} {z w : ℂ}

open AbcStatement_1 w_arith.GoodReduction_1 in
private theorem log_height_le_iff_height_le {K : Type} [Field K] [NumberField K] {x : K} :
    logHeight₁ x ≤ B * finrank ℚ K ↔ ht x ≤ B :=
  (div_le_iff₀ (by exact_mod_cast finrank_pos)).symm

private theorem integral_extension_comparison {K L : Type} [Field K] [NumberField K] [Field L] [NumberField L]
    (i : K →+* ℂ)
    (j : L →+* ℂ) :
      ∃ (M : Type) (_ : Field M) (_ : NumberField M) (k : M →+* ℂ) (φ : K →+* M) (ψ : L →+* M),
      (∀ x, k (φ x) = i x) ∧ ∀ y, k (ψ y) = j y := by
  have := i.toRatAlgHom.equivFieldRange.toLinearEquiv.finiteDimensional
  have := j.toRatAlgHom.equivFieldRange.toLinearEquiv.finiteDimensional
  let M : IntermediateField ℚ ℂ := i.toRatAlgHom.fieldRange ⊔ j.toRatAlgHom.fieldRange
  have : FiniteDimensional ℚ M := IntermediateField.finiteDimensional_sup _ _
  exact ⟨M, inferInstance, {}, algebraMap M ℂ,
    i.codRestrict M fun x => (le_sup_left : _ ≤ M) ⟨x, rfl⟩, j.codRestrict M fun y =>
      (le_sup_right : _ ≤ M) ⟨y, rfl⟩,
    fun _ => rfl, fun _ => rfl⟩

private theorem ArithmeticComplexityBounds.geodesic_functional_estimate (h : ArithmeticComplexityBounds B z) (h' : ArithmeticComplexityBounds B' w) :
    ∃ (M : Type) (_ : Field M) (_ : NumberField M) (k : M →+* ℂ) (x y : M), k x = z ∧ k y = w ∧
      logHeight₁ x ≤ B * finrank ℚ M ∧ logHeight₁ y ≤ B' * finrank ℚ M := by
  obtain ⟨K, _, _, i, x, rfl, hx⟩ := h
  obtain ⟨L, _, _, j, y, rfl, hy⟩ := h'
  obtain ⟨M, _, _, k, φ, ψ, hφ, hψ⟩ := integral_extension_comparison i j
  rw [log_height_le_iff_height_le] at hx hy
  exact ⟨M, _, ‹_›, k, φ x, ψ y, hφ x, hψ y,
    log_height_le_iff_height_le.2 ((w_arith.GoodReduction_1.height_map_2 φ x).trans_le hx),
    log_height_le_iff_height_le.2 ((w_arith.GoodReduction_1.height_map_2 ψ y).trans_le hy)⟩

theorem ArithmeticComplexityBounds.mono (h : ArithmeticComplexityBounds B z) (hB : B ≤ B') : ArithmeticComplexityBounds B' z := by
  obtain ⟨K, _, _, i, x, e, hx⟩ := h
  exact ⟨K, _, ‹_›, i, x, e, hx.trans (mul_le_mul_of_nonneg_right hB (Nat.cast_nonneg _))⟩

theorem ArithmeticComplexityBounds.map (h : ArithmeticComplexityBounds B z) (σ : RingAut ℂ) : ArithmeticComplexityBounds B (σ z) := by
  obtain ⟨K, _, _, i, x, rfl, hx⟩ := h
  exact ⟨K, _, ‹_›, (σ : ℂ →+* ℂ).comp i, x, rfl, hx⟩

theorem ArithmeticComplexityBounds.is_algebraic_of_null_ratios (h : ArithmeticComplexityBounds B z) : IsAlgebraic ℚ z := by
  obtain ⟨K, _, _, i, x, rfl, -⟩ := h
  exact (Algebra.IsAlgebraic.isAlgebraic x).algHom i.toRatAlgHom

theorem ArithmeticComplexityBounds.log_height_ratio_le_1 {K : Type} [Field K] [NumberField K] {i : K →+* ℂ} {x : K}
    (h : ArithmeticComplexityBounds B (i x)) :
    logHeight₁ x ≤ B * finrank ℚ K := by
  obtain ⟨L, _, _, j, y, e, hy⟩ := h
  obtain ⟨M, _, _, k, φ, ψ, hφ, hψ⟩ := integral_extension_comparison i j
  have hxy : φ x = ψ y := k.injective (by rw [hφ, hψ, e])
  rw [log_height_le_iff_height_le] at hy ⊢
  rwa [← w_arith.GoodReduction_1.height_map_2 φ, hxy, w_arith.GoodReduction_1.height_map_2]

theorem ArithmeticComplexityBounds.mul (h : ArithmeticComplexityBounds B z) (h' : ArithmeticComplexityBounds B' w) : ArithmeticComplexityBounds (B + B') (z * w) := by
  obtain ⟨M, _, _, k, x, y, rfl, rfl, hx, hy⟩ := h.geodesic_functional_estimate h'
  exact ⟨M, _, ‹_›, k, x * y, map_mul k x y, by linarith [logHeight₁_mul_le x y]⟩

theorem ArithmeticComplexityBounds.add (h : ArithmeticComplexityBounds B z) (h' : ArithmeticComplexityBounds B' w) : ArithmeticComplexityBounds (B + B' + 1) (z + w) := by
  obtain ⟨M, _, _, k, x, y, rfl, rfl, hx, hy⟩ := h.geodesic_functional_estimate h'
  refine ⟨M, _, ‹_›, k, x + y, map_add k x y, ?_⟩
  have e := logHeight₁_add_le x y
  rw [NumberField.totalWeight_eq_finrank] at e
  have l : Real.log 2 ≤ 1 := by linarith [Real.log_le_sub_one_of_pos two_pos]
  linarith [mul_le_mul_of_nonneg_left l (Nat.cast_nonneg (finrank ℚ M) : (0 : ℝ) ≤ _)]

theorem arithmetic_complexity_bounds_refl (t : ℕ) : ArithmeticComplexityBounds t t := by
  exact ⟨ℚ, _, inferInstance, algebraMap ℚ ℂ, t, map_natCast _ t,
    log_height_le_iff_height_le.2 (w_arith.GoodReduction_1.height_nat_cast_2 t)⟩

theorem ArithmeticComplexityBounds.witt_filtration_finset_prod {d : ℕ} {z : Fin d → ℂ} (h : ∀ j, ArithmeticComplexityBounds B (z j)) : ArithmeticComplexityBounds (d * B) (∏ j, z j) := by
  induction d with
  | zero => exact ⟨ℚ, _, inferInstance, algebraMap ℚ ℂ, 1, by simp, by simp⟩
  | succ d k =>
    rw [Fin.prod_univ_succ]
    exact ((h 0).mul (k fun j => h j.succ)).mono (le_of_eq (by push_cast; ring))

private theorem ArithmeticComplexityBounds.pol_100 {d : ℕ} {z : Fin d → ℂ} (h : ∀ j, ArithmeticComplexityBounds B (z j)) :
    ArithmeticComplexityBounds (d * (B + 1)) (∑ j, z j) := by
  induction d with
  | zero => simpa using arithmetic_complexity_bounds_refl 0
  | succ d k =>
    rw [Fin.sum_univ_succ]
    exact ((h 0).add (k fun j => h j.succ)).mono (le_of_eq (by push_cast; ring))

theorem ArithmeticComplexityBounds.trace {B B' r i : ℕ} {ω z : Fin r → ℂ} (hr : r ≤ B) (hi : i ≤ B) (h : ∀ j,
    ArithmeticComplexityBounds B (ω j))
    (h' : ∀ j, ArithmeticComplexityBounds B' (z j)) : ArithmeticComplexityBounds (submodule_bound_of_finite_ring_bounds B B') (∑ j, ω j ^ i * z j) := by
  have pos {C : ℕ} : (0 : ℝ) ≤ C := Nat.cast_nonneg C
  have term (j : Fin r) : ArithmeticComplexityBounds (B * B + B') (ω j ^ i * z j) := by
    have p := ArithmeticComplexityBounds.witt_filtration_finset_prod (d := i) fun _ => h j
    rw [Fin.prod_const] at p
    exact (p.mono (mul_le_mul_of_nonneg_right (Nat.cast_le.2 hi) pos)).mul (h' j)
  refine (ArithmeticComplexityBounds.pol_100 term).mono ?_
  rw [submodule_bound_of_finite_ring_bounds]
  push_cast
  exact mul_le_mul_of_nonneg_right (Nat.cast_le.2 hr) (by positivity)

theorem log_height_le_of_complexity {K ι : Type} [Field K] [NumberField K] [Fintype ι] {i : K →+* ℂ}
    {x : ι → K}
    (h : ∀ l, ArithmeticComplexityBounds B (i (x l))) : logHeight x ≤ Fintype.card ι * (B * finrank ℚ K) := by
  have join := plane_point_data.log_height_prod_le_sum_1 (fun l => ![x l, 1]) fun _ => ⟨1, rfl⟩
  refine ((logHeight_comp_le (fun l : ι => (l, (0 : Fin 2))) _).trans join).trans ?_
  rw [← Finset.card_univ, ← nsmul_eq_mul]
  exact Finset.sum_le_card_nsmul _ _ _ fun l _ =>
    (logHeight₁_eq_logHeight _).symm.trans_le (h l).log_height_ratio_le_1

end NumberFieldEmbeddings_1

section

open ExplicitBounds_1.AbelianVariety_1 ExplicitBounds_1.is_arithmetic_subgroup
namespace NumberFieldEmbeddings_1

open CategoryTheory

variable {K : faltings_data} [NumberField K] {A A' : AbelianVariety_2 K} {e : base_field →+* ℂ} {g k : ℕ}
    {ι : Type}

section
open Matrix

omit [NumberField K] in
theorem Com_100.exists_integral_of_interval_pairing (F : Com_100 A e g) (F' : Com_100 A' e g)
    (T : Matrix (Fin g) (Fin g) ℂ) (kernel : ∀ z, F.exp z = 0 → F'.exp (T *ᵥ z) = 0) :
    ∃ a : Matrix (polynomial_map_family_condition g) (polynomial_map_family_condition g) ℤ, T * F.period = F'.period * a.map ((↑) : ℤ → ℂ) := by
  choose c hc using fun l : polynomial_map_family_condition g =>
    (F'.kernel _).1 (kernel _ ((F.kernel _).2 ⟨Pi.single l 1, rfl⟩))
  refine ⟨of fun i l => c l i, ?_⟩
  ext i l
  simpa [mulVec, dotProduct, Pi.single_apply, mul_apply] using congrFun (hc l) i

theorem FlatGradedFrame.eq_one_of_frame_mul_eq {P : Matrix (Fin g) (polynomial_map_family_condition g) ℂ} {j : Matrix (polynomial_map_family_condition g) (polynomial_map_family_condition g) ℝ}
    (p : FlatGradedFrame P j)
    {c : Matrix (polynomial_map_family_condition g) (polynomial_map_family_condition g) ℤ} (h : P * c.map ((↑) : ℤ → ℂ) = P) : c = 1 := by
  ext i l
  have := p.2.1 (a₁ := fun i => (c i l : ℝ)) (a₂ := fun i =>
    ((1 : Matrix (polynomial_map_family_condition g) (polynomial_map_family_condition g) ℤ) i l : ℝ))
    (funext fun r => by
      simpa [mulVec, dotProduct, one_apply, mul_apply, apply_ite] using congrFun₂ h r l)
  exact_mod_cast congrFun this i

omit [NumberField K] in
theorem Com_100.is_of_fin_add_order_torsion (F : Com_100 A e g) (N : ℕ+) (m : polynomial_map_family_condition g → ℤ) :
    IsOfFinAddOrder (F.torsion fun i => m i / N) := by
  have inj : Function.Injective (integral_realization_type.map_abelian_variety_points A e rfl : faltings_model_data A →+ _) :=
    map_abelian_variety_points_injective (dedekind_domain_field_condition_2.proper_model A) e rfl
  refine isOfFinAddOrder_iff_nsmul_eq_zero.2 ⟨N, N.pos, inj ?_⟩
  rw [map_zero, ← F.torsion.map_nsmul, F.map_torsion, F.kernel]
  exact ⟨m, congrArg _ (funext fun i => by simp [mul_div_cancel₀])⟩

theorem arithmetic_geometry_condition.uniformization_kernel_comparison (h : arithmetic_geometry_condition) (F : Com_100 A e g) (F' : Com_100 A' e g)
    (T : (Fin g → ℂ) ≃ₗ[ℂ] (Fin g → ℂ)) (kernel : ∀ z, F'.exp (T z) = 0 ↔ F.exp z = 0)
    (action : ∀ (s : faltings_field_data K) (P : faltings_model_data A) (P' : faltings_model_data A') z w,
      IsOfFinAddOrder P → integral_realization_type.map_abelian_variety_points A e rfl P = F.exp z →
      integral_realization_type.map_abelian_variety_points A' e rfl P' = F'.exp (T z) →
        integral_realization_type.map_abelian_variety_points A e rfl (s • P) = F.exp w →
        integral_realization_type.map_abelian_variety_points A' e rfl (s • P') = F'.exp (T w)) :
    Isomorphic_1 A A' := by
  obtain ⟨a, ha⟩ := F.exists_integral_of_interval_pairing F' (LinearMap.toMatrix' T.toLinearMap) fun z hz => by
    rw [LinearMap.toMatrix'_mulVec]
    exact (kernel z).2 hz
  obtain ⟨b, hb⟩ := F'.exists_integral_of_interval_pairing F (LinearMap.toMatrix' T.symm.toLinearMap) fun z hz => by
    rw [LinearMap.toMatrix'_mulVec]
    exact (kernel _).1 ((congrArg F'.exp (T.apply_symm_apply z)).trans hz)
  have unit : IsUnit a := by
    refine IsUnit.of_mul_eq_one_right b (F.flat_graded_frame.eq_one_of_frame_mul_eq ?_)
    rw [show (b * a).map ((↑) : ℤ → ℂ) = b.map (↑) * a.map (↑) from Matrix.map_mul
      (f := Int.castRingHom ℂ),
      ← Matrix.mul_assoc, ← hb, Matrix.mul_assoc, ← ha, ← Matrix.mul_assoc,
        ← LinearMap.toMatrix'_comp]
    simp
  have linear := (matrix_correspondence_iff_intertwining F.flat_graded_frame F'.flat_graded_frame).2 ⟨_, ha⟩
  obtain ⟨φ, -, hφ⟩ := F.exists_map_of_matrix_correspondence F' linear
  have value : ∀ q, integral_realization_type.map_abelian_variety_points A' e rfl (φ (F.torsion q)) = F'.exp
    (T (F.period *ᵥ fun i => (q i : ℂ))) := fun q => by
    have : T (F.period *ᵥ fun i => (q i : ℂ)) =
        LinearMap.toMatrix' T.toLinearMap *ᵥ F.period *ᵥ fun i => (q i : ℂ) :=
          (LinearMap.toMatrix'_mulVec _ _).symm
    rw [hφ, F'.map_torsion, this, mulVec_mulVec, ha, ← mulVec_mulVec]
    congr 2
    funext i
    simp [mulVec, dotProduct]
  have inj : Function.Injective (integral_realization_type.map_abelian_variety_points A' e rfl : faltings_model_data A' →+ _) :=
    map_abelian_variety_points_injective (dedekind_domain_field_condition_2.proper_model A') e rfl
  obtain ⟨f, ψ, hf, -⟩ := (h K A A' e g F F' a linear).2 unit fun s =>
    (Com_100.smul_torsion_equivariance hφ hφ s).2 fun N m => by
      choose n hn using fun i => ZMod.intCast_surjective (((F.law s).map (· N) *ᵥ fun i =>
        (m i : ZMod N)) i)
      have hs := (F.exponent_comparison s N m n).2 (funext hn).symm
      refine inj ?_
      rw [hs, value]
      exact action s _ _ _ _ (F.is_of_fin_add_order_torsion N m) (F.map_torsion _) (value _)
        (hs ▸ F.map_torsion _)
  exact ⟨f, ψ, hf⟩

end

section
open AlgebraicGeometry

theorem eval_section_pullback {R : Type} [CommRing R] {X Y : Scheme} (P : Spec (.of R) ⟶ X)
    (f : X ⟶ Y) (U : Y.Opens)
    (s : Γ(Y, U)) : eval_section_at_point P (f ⁻¹ᵁ U) (f.app U s) = eval_section_at_point (P ≫ f) U s := by
  unfold eval_section_at_point
  by_cases h : ⊤ ≤ P ⁻¹ᵁ f ⁻¹ᵁ U
  · rw [dite_eq_left h, dite_eq_left (show ⊤ ≤ (P ≫ f) ⁻¹ᵁ U from h), Scheme.Hom.comp_appLE]
    rfl
  · rw [dite_eq_right h, dite_eq_right (show ¬ ⊤ ≤ (P ≫ f) ⁻¹ᵁ U from h)]

variable {F : Type} [Field F] {X Y : Over (Spec (.of F))} (c : AffineRatioCover Y ι) (f : X ≅ Y)

instance : IsIso f.hom.left := ((Over.forget _).mapIso f).isIso_hom

noncomputable def AffineRatioCover.exi_108 : AffineRatioCover X ι where
  domain j := f.hom.left ⁻¹ᵁ c.domain j
  ratio j i := f.hom.left.app _ (c.ratio j i)
  affine j := (c.affine j).preimage f.hom.left
  cover := by rw [← Scheme.Hom.preimage_iSup, c.cover, Scheme.Hom.preimage_top]
  tangent_minor_self_eq_one j := by rw [c.tangent_minor_self_eq_one, map_one]
  inf_eq i j := by rw [← Scheme.preimage_basicOpen, ← c.inf_eq, Scheme.Hom.preimage_inf]
  ratio_mul R _ P i j l hi hj := by
    rw [eval_section_pullback, eval_section_pullback, eval_section_pullback]
    exact c.ratio_mul R (P ≫ f.hom.left) i j l hi hj
  generate j s := by
    obtain ⟨s, rfl⟩ := (ConcreteCategory.bijective_of_isIso (f.hom.left.app (c.domain j))).2 s
    obtain ⟨p, hp⟩ := c.generate j s
    refine ⟨p, fun R _ e P hP => ?_⟩
    simp only [eval_section_pullback]
    exact hp R e (P ≫ f.hom) hP

theorem AffineRatioCover.pullback_point_condition_iff {R : Type} [CommRing R] (P : Spec (.of R) ⟶ X.left) (x : ι →
    R) :
    (c.exi_108 f).represents_in_ratio_cover P x ↔ c.represents_in_ratio_cover (P ≫ f.hom.left) x := by
  simp only [AffineRatioCover.represents_in_ratio_cover, AffineRatioCover.exi_108, eval_section_pullback]
  rfl

end

omit [NumberField K] in
theorem abelian_variety_height_condition_2.the_101 {H : ℕ} {p : K → Prop} (h : abelian_variety_height_condition_2 H p A')
    (i : Isomorphic_1 A A') :
    abelian_variety_height_condition_2 H p A := by
  obtain ⟨f, φ, hφ⟩ := i
  obtain ⟨m, hm, d, hd, c, o, S, origin, ho, hS, points⟩ := h
  have mor : ∀ P : faltings_model_data A, (φ P).point_morphism = P.point_morphism ≫ f.hom.left :=
    fun P => congrArg CommaMorphism.left (hφ P)
  refine ⟨m, hm, d, hd, c.exi_108 f, o, S, ?_, ho, hS, fun y => Iff.trans ⟨?_, ?_⟩ (points y)⟩
  · rw [c.pullback_point_condition_iff, ← mor, map_zero]
    exact origin
  · rintro ⟨P, hP⟩
    exact ⟨φ P, mor P ▸ (c.pullback_point_condition_iff f _ y).1 hP⟩
  · rintro ⟨P, hP⟩
    refine ⟨Additive.ofMul (P.point_morphism_1 ≫ f.inv), (c.pullback_point_condition_iff f _ y).2 ?_⟩
    have : P.point_morphism = ((P.point_morphism_1 ≫ f.inv) ≫ f.hom).left := by
      rw [Category.assoc, f.inv_hom_id, Category.comp_id]
      rfl
    rw [this] at hP
    exact hP

end NumberFieldEmbeddings_1

end

section

open ExplicitBounds_1 ExplicitBounds_1.AbelianVariety_1 ExplicitBounds_1.is_arithmetic_subgroup ExplicitBounds_1.torsion_conjecture ExplicitBounds_1.SchemeModel ExplicitBounds_1.ArithmeticLinearAlgebra
namespace NumberFieldEmbeddings_1

open CategoryTheory AlgebraicGeometry

variable {K : faltings_data} [NumberField K] {A A' : AbelianVariety_2 K} {e : base_field →+* ℂ} {g k : ℕ}
    {ι : Type}

section
variable [Fintype ι] {C : Type} [AddCommGroup C] {Γ : Subgroup (RingAut ℂ)} {X : SeparatingFormFamily g k C Γ}
  {ψ : ι → period_coordinate_space (Fin g) → ℂ} {f : (Fin g → ℂ) → ι → ℂ} {Λ : AddSubgroup (Fin g → ℂ)}

theorem SeparatingFormFamily.IntegralProjectiveFamily.tor (h : X.IntegralProjectiveFamily ψ f Λ)
    (is_algebraic_of_is_integral_adjoin : ∀ i (n : ℕ) x, n ≠ 0 → X.map (n • x) = 0 → IsAlgebraic ℚ (ψ i x)) :
      NonvanishingHolomorphicLift e Λ f := by
  obtain ⟨P, hP⟩ := X.exi_130.exists_period_linear_equiv
  refine ⟨h.embeds.1, h.embeds.2, h.embeds.4, h.embeds.3, h.embeds.5, fun z n n₀ m => ?_⟩
  obtain ⟨a, rfl⟩ := P.surjective z
  rw [← map_nsmul, hP, h.mem_iff] at m
  obtain ⟨c, -, hc⟩ := h.value a
  choose y hy using fun i => torsion_conjecture.exists_preimage_of_algebraic_1 e
    (is_algebraic_of_is_integral_adjoin i n (16 • a) n₀ (by rw [smul_comm, map_nsmul, m, smul_zero]))
  exact ⟨c, y, hP ▸ hc.trans (congrArg _ (funext fun i => (hy i).symm))⟩

theorem SeparatingFormFamily.IntegralProjectiveFamily.equivariant_period_action (h : X.IntegralProjectiveFamily ψ f Λ) (s : X.TranslationInvariantForms ψ) {σ : Γ} {n : ℕ}
    (n₀ : n ≠ 0) {a a' : period_coordinate_space (Fin g)}
    (ha : X.map (n • a) = 0) (e : X.action σ (X.map a) = X.map a') :
      conjugate_coordinate_condition f σ.1 (period_vector X.Ω a) (period_vector X.Ω a') := by
  obtain ⟨P, hP⟩ := X.exi_130.exists_period_linear_equiv
  obtain ⟨b, rfl⟩ : ∃ b, n • b = a :=
    ⟨(n : ℝ)⁻¹ • a, by rw [← Nat.cast_smul_eq_nsmul ℝ, smul_inv_smul₀ (Nat.cast_ne_zero.2 n₀)]⟩
  obtain ⟨b', hb⟩ := X.surjective (X.action σ (X.map b))
  obtain ⟨c, -, hc⟩ := h.value (n • b)
  obtain ⟨c', c₀, hc'⟩ := h.value (n • b')
  obtain ⟨d, hd⟩ := (h.embeds.fibre (period_vector X.Ω (n • b')) (period_vector X.Ω a')).2 (by
    rw [← hP, ← map_sub, hP, h.mem_iff, map_sub, ← e, map_nsmul, hb, map_nsmul, map_nsmul,
      sub_self])
  refine ⟨σ.1 c * c'⁻¹ * d, funext fun i => ?_⟩
  rw [mul_smul, ← hd, hc, hc', smul_smul _ c', inv_mul_cancel_right₀ c₀, Pi.smul_apply,
    Pi.smul_apply, smul_eq_mul,
    map_mul, ← mul_smul, ← mul_smul, s.form_transform_self σ i n b b' n₀ (by
      rwa [sq, mul_smul]) hb.symm, smul_eq_mul]

theorem SeparatingFormFamily.IntegralProjectiveFamily.exists_galois_intertwiner (h : X.IntegralProjectiveFamily ψ f Λ) (s : X.TranslationInvariantForms ψ)
    (tor : NonvanishingHolomorphicLift e Λ f) (σ : Γ) :
    ∃ φ, quotient_equivariance (Λ := Λ) f σ.1 φ := by
  obtain ⟨P, hP⟩ := X.exi_130.exists_period_linear_equiv
  obtain ⟨γ, hγ⟩ := exists_automorphism_between_embeddings e (σ.1.toRingHom.comp e)
  have pre : ∀ (n : ℕ) a', n • P a' ∈ Λ → ∃ a, X.map (n • a) = 0 ∧
    X.action σ (X.map a) = X.map a' := fun n a' m => by
    obtain ⟨a, ha⟩ := X.surjective (X.action σ⁻¹ (X.map a'))
    rw [← map_nsmul, hP, h.mem_iff] at m
    exact ⟨a, by rw [map_nsmul, ha, ← map_nsmul, ← map_nsmul, m, map_zero], by
      rw [ha, ← Module.End.mul_apply, ← map_mul, mul_inv_cancel, map_one, Module.End.one_apply]⟩
  refine dedekind_domain_field_condition_2.exists_conjugate_torsion_coordinates tor (fun x => (hγ x).symm) (fun z n n₀ m =>
    ?_) fun w w' n n₀ m m' => ?_
  · obtain ⟨a, rfl⟩ := P.surjective z
    obtain ⟨a', ha⟩ := X.surjective (X.action σ (X.map a))
    rw [← map_nsmul, hP, h.mem_iff] at m
    exact ⟨_, hP ▸ h.equivariant_period_action s n₀ m ha.symm⟩
  · obtain ⟨a', rfl⟩ := P.surjective w
    obtain ⟨b', rfl⟩ := P.surjective w'
    obtain ⟨a, ha, ha'⟩ := pre n a' m
    obtain ⟨b, hb, hb'⟩ := pre n b' m'
    refine ⟨P a, P b, ?_⟩
    rw [← map_add, ← map_add, hP]
    exact ⟨h.equivariant_period_action s n₀ ha ha', h.equivariant_period_action s n₀ hb hb', h.equivariant_period_action s n₀
      (by rw [smul_add, map_add, ha, hb, add_zero]) (by rw [map_add, map_add, ha', hb', map_add])⟩

end

theorem exists_local_uniform_crt [Fintype ι] (frames : complex_uniformization_condition) (linear : arithmetic_geometry_condition)
    {F : Com_100 A e g}
    {X : SeparatingFormFamily g k _ _} (cover : F.Isc_100 X) {ψ : ι → period_coordinate_space (Fin g) →
      ℂ} {f Λ} (s : X.TranslationInvariantForms ψ) (h : X.IntegralProjectiveFamily ψ f Λ)
    (is_algebraic_of_is_integral_adjoin : ∀ i (n : ℕ) x, n ≠ 0 → X.map (n • x) = 0 → IsAlgebraic ℚ (ψ i x)) :
    ∃ (A' : AbelianVariety_2 K) (c : AffineRatioCover A'.X ι), Isomorphic_1 A A' ∧
      (∀ y : ι → base_field, (e ∘ y = fun i => ψ i 0) →
        c.represents_in_ratio_cover (0 : faltings_model_data A').point_morphism y) ∧
      ∀ y : ι → base_field, (∃ P : faltings_model_data A', c.represents_in_ratio_cover P.point_morphism y) ↔ y ≠ 0 ∧ ∃ z,
        ∃ a : ℂ, e ∘ y = a • f z := by
  have tor := h.tor (e := e) is_algebraic_of_is_integral_adjoin
  obtain ⟨B, c, u, hu⟩ := tor.exists_surjective_chart_isomorphism K fun σ hσ =>
    h.exists_galois_intertwiner s tor ⟨σ, by rintro _ ⟨x, hx, rfl⟩; exact hσ x hx⟩
  obtain rfl : faltings_bound ⟨B.X, B.grp, B.proper, B.integral⟩ = g :=
    (hu.variety_complexity_eq_finrank tor).trans (by simp)
  obtain ⟨F'⟩ := ((frames K).2 ⟨B.X, B.grp, B.proper, B.integral⟩ e).1
  obtain ⟨T, hT⟩ :=
    hu.exists_linear_equiv_of_abelian_exp tor (w := F'.exp) ⟨F'.exp_parameter_spec.1, F'.exp_parameter_spec.2, F'.exp_parameter_spec.3, F'.exp_parameter_spec.4⟩
  obtain ⟨⟨N, N₀, hN⟩, act⟩ := cover
  obtain ⟨P, hP⟩ := X.exi_130.exists_period_linear_equiv
  let L := N.toLinearEquiv' (N.invertibleOfIsUnitDet N₀.isUnit)
  have rep : ∀ z, ∃ a, F.exp z = X.map a ∧ F'.exp (L.symm.trans T.symm.toLinearEquiv z) = u
    (period_vector X.Ω a) := fun z => by
    obtain ⟨z, rfl⟩ := L.surjective z
    obtain ⟨a, rfl⟩ := P.surjective z
    rw [hP]
    exact ⟨a, (hN a).symm, (hT _).trans (congrArg u (by simp))⟩
  have desc : ∀ (y : ι → base_field) z (a : ℂ), a ≠ 0 → e ∘ y = a • f z →
      ∃ Q : weierstrass_representation_space B, c.has_point_coordinates Q.point_morphism y ∧ variety_base_change.map_abelian_variety_points B e rfl Q = u z :=
        fun y z a a₀ hy => by
    obtain ⟨Q, hQ, hQ'⟩ :=
      AffineCoordinateCover.has_point_coordinates.ten_variable_degree_induction c (algebraMap K base_field) e (P := (u z).point_morphism_1)
      ((hu.co z).represents_iff_exists_unit_smul.2 ⟨Units.mk0 a a₀, hy⟩)
    exact ⟨Q, hQ, variety_base_change.ext hQ'⟩
  refine ⟨⟨B.X, B.grp, B.proper, B.integral⟩, ⟨c.U, c.t, c.vanishing_of_homogeneous_saturation, c.cover, c.one, c.inf, c.mul,
    c.gen⟩,
    linear.uniformization_kernel_comparison F F' (L.symm.trans T.symm.toLinearEquiv) (fun z =>
      ?_) fun γ Q Q' z w fin hQ hQ' hw => ?_,
    fun y hy => ?_, fun y => ⟨fun ⟨Q, hQ⟩ => ?_, fun ⟨y₀, z, a, hy⟩ => ?_⟩⟩
  · obtain ⟨a, ha, ha'⟩ := rep z
    rw [ha, ha', ← h.mem_iff]
    exact SetLike.ext_iff.1 hu.ker _
  · obtain ⟨a, ha, ha'⟩ := rep z
    obtain ⟨b, hb, hb'⟩ := rep w
    obtain ⟨σ, hσ⟩ := exists_complex_automorphism_extending_2 e γ.1
    obtain ⟨n, n₀, hn⟩ := isOfFinAddOrder_iff_nsmul_eq_zero.1 fin
    rw [hb']
    refine (hu.galois_point_eq_iff (g := γ) hσ (hQ'.trans ha') _).2 (h.equivariant_period_action s
      (σ := ⟨σ, by rintro _ ⟨x, hx, rfl⟩; rw [hσ, γ.2 x hx]⟩) n₀.ne'
      (by rw [map_nsmul, ← ha, ← hQ, ← map_nsmul, hn, map_zero]) (integral_realization_type.ext ?_))
    rw [act, ← ha, ← hb, ← hQ, ← hw]
    change spec_map (σ : ℂ →+* ℂ) ≫ spec_map e ≫ Q.point_morphism = spec_map e ≫ spec_map
      (γ.1 : base_field →+* base_field) ≫ Q.point_morphism
    rw [← Category.assoc, ← Category.assoc, ← Spec.map_comp, ← Spec.map_comp]
    exact congrArg (spec_map · ≫ Q.point_morphism) (RingHom.ext hσ)
  · obtain ⟨a, a₀, ha⟩ := h.value 0
    rw [← hP, map_zero, smul_zero, ← hy, ← inv_smul_eq_iff₀ a₀] at ha
    obtain ⟨Q, hQ, hQ'⟩ := desc y 0 _ (inv_ne_zero a₀) ha.symm
    obtain rfl : Q = 0 :=
      base_change_points_apply B e (hQ'.trans ((map_zero u).trans (map_zero _).symm))
    exact hQ
  · obtain ⟨z, hz⟩ := hu.surj (variety_base_change.map_abelian_variety_points B e rfl Q)
    obtain ⟨a, ha⟩ := (hz ▸ hu.co z).represents_iff_exists_unit_smul.1 (AffineCoordinateCover.has_point_coordinates.map c e hQ)
    exact ⟨hQ.elim fun j k => Function.ne_iff.2 ⟨j, k.2.1.ne_zero⟩, z, a, ha⟩
  · exact (desc y z a (fun k => y₀ (funext fun i => by
      simpa [k] using congrFun hy i)) hy).imp fun _ k => k.1

end NumberFieldEmbeddings_1

end
