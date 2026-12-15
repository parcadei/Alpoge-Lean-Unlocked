module

public import P.MemOfTowerConstants_M94884

@[expose] public section

open Filter Topology Asymptotics MeasureTheory
open scoped NNReal BigOperators

namespace Ari_102.number_field_zeta_condition.FiniteSetMeasure
open UltrafilterScale EquivariantCone FiniteCountingMeasure_1

variable {R : UltrafilterScale} (W : EquivariantCone R) {σ : Type} [Fintype σ]

theorem coordinate_weight_norm_sq_le {Z : σ → prime_residue_family} (h : Inv_100 R Z) (o : σ → Fin R.n) {t : σ → ℝ≥0}
    {b : ℝ} (ht : ∀ α, (t α : ℝ) ≤ b) :
    isi_100 (W.K Z (indexed_coordinate_pair_weight o t)) ^ 2 ≤ Fintype.card σ * (b ^ 2 * W.determinant_product_equations_of_fintype) := by
  classical
  rw [MetricConeWithPairing.norm_sq_eq_step_sum, bilinear_form_eq_sum_min W h, ← nsmul_eq_mul, ← Finset.card_univ, ← Finset.sum_const]
  refine Finset.sum_le_sum fun α _ => ?_
  obtain ⟨z, hz⟩ := h.1 α
  have s : ∑ j : Fin R.n, ∑ j' : Fin R.n, (indexed_coordinate_pair_weight o t (α, j) : ℝ) * indexed_coordinate_pair_weight o t (α, j') *
      ((min (j : ℕ) j' + 1) * W.κ) = (t α : ℝ) ^ 2 * ((o α + 1) * W.κ) := by
    simp [indexed_coordinate_pair_weight, exists_character_of_lie_compatibility, Finset.sum_ite_eq', apply_ite, pow_two, mul_assoc]
  rw [s, ← residue_point_norm_sq W hz]
  refine (pow_le_pow_left₀ dist_nonneg (residue_point_norm_le W hz _) 2).trans ?_
  rw [mul_pow, Real.sq_sqrt (cardinality_bound_nonneg W)]
  exact mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (t α).2 (ht α) 2) (cardinality_bound_nonneg W)

variable [DecidableEq σ] {𝔖 : Set (ℕ → ℝ)} {P : ℕ → ℕ} {z : σ → ℕ → ℝ} {A C : σ → prime_residue_family}

theorem prime_residue_update_bound (hP : ∀ᶠ i in (R.U : Filter ℕ), P i ∈ R.exists_group_factorization i) (hg : W.Num_100 𝔖 P)
    (hz : ∀ α, Tow_100 R 𝔖 (z α)) (o : σ → Fin R.n) (k : σ → ℕ) (h : R.prime_residue_bounds A z) {α : σ}
    {X : prime_residue_family} (h' : R.prime_residue_bounds (Function.update A α X) z)
    (hc : R.SubmodulePreorder (fun i => P i ^ k α) (A α) X) {δ N : ℝ} (prime_bound_le : 0 ≤ δ)
    (hδ : (32 * R.n * k α + 64 * R.n ^ 2) * W.determinant_product_equations_of_fintype ≤ δ ^ 2)
    (hN : isi_100 (W.K A (indexed_coordinate_pair_weight o fun α => k α)) ≤ N) :
    dist (W.ν (.fin P) (W.K A (indexed_coordinate_pair_weight o fun α => k α)))
      (W.ν (.fin P) (W.K (Function.update A α X) (indexed_coordinate_pair_weight o fun α => k α))) ^ 2 ≤
      8 * δ * N + 4 * δ ^ 2 := by
  have hX := h'.specialization_add_smul α
  rw [Function.update_self] at hX
  have hd := (locus_distance_of_submodule_preorder W (o α) hP hg (hz α) (h.specialization_add_smul α) hX (k α) hc).trans hδ
  have := prime_residue_bound_update W (affine_relations_of_eventual_factorization hP) hg.1 (fun β => mem_of_tower_constants (hz β)) α h h'
    (indexed_coordinate_pair_weight o fun α => k α) (t := k α) (fun _ => rfl)
    ((pow_le_pow_iff_left₀ dist_nonneg prime_bound_le two_ne_zero).1 hd)
  nlinarith

theorem valuation_distance_of_piecewise_bounds {𝔭 : PadicComplexValuation} (a : σ × Fin R.n → ℝ≥0) {e : ℝ}
    (step : ∀ (s : Finset σ) (α : σ), α ∉ s →
      dist (W.ν 𝔭 (W.K (s.piecewise C A) a)) (W.ν 𝔭 (W.K ((insert α s).piecewise C A) a)) ≤ e) :
    dist (W.ν 𝔭 (W.K A a)) (W.ν 𝔭 (W.K C a)) ≤ Fintype.card σ * e := by
  have key (s : Finset σ) :
      dist (W.ν 𝔭 (W.K A a)) (W.ν 𝔭 (W.K (s.piecewise C A) a)) ≤ s.card * e := by
    induction s using Finset.induction_on with
    | empty => simp
    | insert α s hα ih =>
      rw [Finset.card_insert_of_notMem hα, Nat.cast_succ]
      linarith [dist_triangle (W.ν 𝔭 (W.K A a)) (W.ν 𝔭 (W.K (s.piecewise C A) a))
        (W.ν 𝔭 (W.K ((insert α s).piecewise C A) a)), step s α hα]
  simpa using key Finset.univ

theorem residue_bounds_piecewise (hP : ∀ᶠ i in (R.U : Filter ℕ), P i ∈ R.exists_group_factorization i) (hg : W.Num_100 𝔖 P)
    (hz : ∀ α, Tow_100 R 𝔖 (z α)) (o : σ → Fin R.n) (k : σ → ℕ)
    (h : ∀ s : Finset σ, R.prime_residue_bounds (s.piecewise C A) z)
    (hc : ∀ α, R.SubmodulePreorder (fun i => P i ^ k α) (A α) (C α)) {b δ e : ℝ} (hk : ∀ α, (k α : ℝ) ≤ b)
    (prime_bound_le : 0 ≤ δ) (hδ : (32 * R.n * b + 64 * R.n ^ 2) * W.determinant_product_equations_of_fintype ≤ δ ^ 2) (he0 : 0 ≤ e)
    (he : 8 * δ * √(Fintype.card σ * (b ^ 2 * W.determinant_product_equations_of_fintype)) + 4 * δ ^ 2 ≤ e ^ 2) :
    dist (W.ν (.fin P) (W.K A (indexed_coordinate_pair_weight o fun α => k α)))
      (W.ν (.fin P) (W.K C (indexed_coordinate_pair_weight o fun α => k α))) ≤ Fintype.card σ * e := by
  refine valuation_distance_of_piecewise_bounds W _ fun s α hα => ?_
  have h' := h (insert α s)
  rw [Finset.piecewise_insert] at h' ⊢
  have hc' : R.SubmodulePreorder (fun i => P i ^ k α) (s.piecewise C A α) (C α) := by
    rw [Finset.piecewise_eq_of_notMem _ _ _ hα]; exact hc α
  have hN := (le_abs_self _).trans (Real.abs_le_sqrt
    (coordinate_weight_norm_sq_le W (Inv_100.invariant_siegel_family_of_specialization (h s)) o (t := fun α => k α) hk))
  refine (pow_le_pow_iff_left₀ dist_nonneg he0 two_ne_zero).1
    ((prime_residue_update_bound W hP hg hz o k (h s) h' hc' prime_bound_le ?_ hN).trans he)
  nlinarith [mul_le_mul_of_nonneg_right (hk α) (mul_nonneg R.n.cast_nonneg (cardinality_bound_nonneg W))]

theorem eventually_exists_quadratic_slack (c c' : ℝ) {M η : ℝ} (hM : 0 ≤ M) (hη : 0 < η) :
    ∀ᶠ r : ℕ in atTop, ∃ δ, 0 ≤ δ ∧ c * r + c' ≤ δ ^ 2 ∧
      8 * δ * (M * r) + 4 * δ ^ 2 ≤ (η * r) ^ 2 := by
  set A := |c| + |c'| + 1
  set T := (8 * M * √A + 4 * A) / η ^ 2 + 1
  refine eventually_atTop.2 ⟨⌈T ^ 2⌉₊, fun r hr => ?_⟩
  have hA : 0 ≤ A := by positivity
  have hr' : T ≤ √(r : ℝ) := Real.le_sqrt_of_sq_le (Nat.ceil_le.1 hr)
  have hu : 1 ≤ √(r : ℝ) := (le_add_of_nonneg_left (by positivity)).trans hr'
  have hs := Real.sq_sqrt r.cast_nonneg
  set u := √(r : ℝ)
  have h5 : √A ^ 2 * u ^ 2 = A * r := by rw [Real.sq_sqrt hA, hs]
  refine ⟨√A * u, by positivity, ?_, ?_⟩
  · nlinarith [mul_le_mul_of_nonneg_right (le_abs_self c) r.cast_nonneg, le_abs_self c',
      le_mul_of_one_le_right (abs_nonneg c') (show (1 : ℝ) ≤ r by nlinarith)]
  have : 8 * M * √A + 4 * A ≤ η ^ 2 * u := by
    have := mul_le_mul_of_nonneg_left hr' (sq_nonneg η)
    rw [mul_add, mul_div_cancel₀ _ (by positivity)] at this; nlinarith
  rw [← hs]
  nlinarith [mul_le_mul_of_nonneg_right this (pow_nonneg (zero_le_one.trans hu) 3),
    mul_le_mul_of_nonneg_left (pow_le_pow_right₀ hu (show 2 ≤ 3 by norm_num)) hA]

end Ari_102.number_field_zeta_condition.FiniteSetMeasure
