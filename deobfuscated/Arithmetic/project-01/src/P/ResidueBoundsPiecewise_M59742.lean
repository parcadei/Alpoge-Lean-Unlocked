module

public import P.MemOfTowerConstants_M94884

@[expose] public section

open Filter Topology Asymptotics MeasureTheory
open scoped NNReal BigOperators

namespace Ari_102.number_field_zeta_condition.FiniteSetMeasure
open UltrafilterScale EquivariantCone FiniteCountingMeasure_1

variable {R : UltrafilterScale} (W : EquivariantCone R) {σ : Type} [Fintype σ]

theorem coordinate_weight_norm_sq_le {Z : σ → prime_residue_family} (h : Inv_100 R Z) (o : σ → Fin R.n) {t : σ → ℝ≥0} {b : ℝ}
    (ht : ∀ α, (t α : ℝ) ≤ b) : isi_100 (W.K Z (indexed_coordinate_pair_weight o t)) ^ 2 ≤ Fintype.card σ * (b ^ 2 * W.determinant_product_equations_of_fintype) := by
  rw [MetricConeWithPairing.norm_sq_eq_step_sum, W.bilinear_form_eq_sum_min h, ← nsmul_eq_mul]
  refine Finset.sum_le_card_nsmul _ _ _ fun α _ => ?_
  have block : ∑ j : Fin R.n, ∑ j' : Fin R.n, (indexed_coordinate_pair_weight o t (α, j) : ℝ) * indexed_coordinate_pair_weight o t (α, j') *
      ((min (j : ℕ) j' + 1) * W.κ) = t α ^ 2 * ((((o α : ℕ) + 1 : ℕ) : ℝ) * W.κ) := by
    simp [indexed_coordinate_pair_weight, exists_character_of_lie_compatibility, apply_ite NNReal.toReal, sq]
  have hκ := W.quadratic_bound.le
  have hb : 0 ≤ b := (t α).coe_nonneg.trans (ht α)
  rw [block, determinant_product_equations_of_fintype]
  gcongr
  exacts [ht α, (o α).2]

variable [DecidableEq σ] {𝔖 : Set (ℕ → ℝ)} {P : ℕ → ℕ} {z : σ → ℕ → ℝ} {A C : σ → prime_residue_family}

theorem prime_residue_update_bound (hP : ∀ᶠ i in (R.U : Filter ℕ), P i ∈ R.exists_group_factorization i) (hg : W.Num_100 𝔖 P) (hz : ∀ α, Tow_100 R 𝔖 (z α))
    (o : σ → Fin R.n) (k : σ → ℕ) (h : R.prime_residue_bounds A z) {α : σ} {X : prime_residue_family} (h' : R.prime_residue_bounds (Function.update A α X) z)
    (hc : R.SubmodulePreorder (fun i => P i ^ k α) (A α) X) {δ N : ℝ} (prime_bound_le : 0 ≤ δ)
    (hδ : (32 * R.n * k α + 64 * R.n ^ 2) * W.determinant_product_equations_of_fintype ≤ δ ^ 2) (hN : isi_100 (W.K A (indexed_coordinate_pair_weight o fun α => k α)) ≤ N) :
    dist (W.ν (.fin P) (W.K A (indexed_coordinate_pair_weight o fun α => k α)))
      (W.ν (.fin P) (W.K (Function.update A α X) (indexed_coordinate_pair_weight o fun α => k α))) ^ 2 ≤ 8 * δ * N + 4 * δ ^ 2 := by
  have hX : R.locus_weight_bound X (z α) := by simpa only [Function.update_self] using h'.specialization_add_smul α
  have h_loc_9582 := (locus_distance_of_submodule_preorder W (o α) hP hg (hz α) (h.specialization_add_smul α) hX (k α) hc).trans hδ
  refine (W.prime_residue_bound_update (o := o α) (affine_relations_of_eventual_factorization hP) hg.1 (fun β => mem_of_tower_constants (hz β)) α h h' _ (fun _ => rfl)
    (le_of_sq_le_sq h_loc_9582 prime_bound_le)).trans ?_
  gcongr

theorem valuation_distance_of_piecewise_bounds {𝔭 : PadicComplexValuation} (a : σ × Fin R.n → ℝ≥0) {e : ℝ}
    (step : ∀ (s : Finset σ) (α : σ), α ∉ s →
      dist (W.ν 𝔭 (W.K (s.piecewise C A) a)) (W.ν 𝔭 (W.K ((insert α s).piecewise C A) a)) ≤ e) :
    dist (W.ν 𝔭 (W.K A a)) (W.ν 𝔭 (W.K C a)) ≤ Fintype.card σ * e := by
  have chain : ∀ s : Finset σ, dist (W.ν 𝔭 (W.K A a)) (W.ν 𝔭 (W.K (s.piecewise C A) a)) ≤ s.card * e := fun s => by
    induction s using Finset.induction_on with
    | empty => simp
    | insert α s hα ih =>
      rw [Finset.card_insert_of_notMem hα, Nat.cast_succ, add_one_mul]
      exact (dist_triangle _ _ _).trans (add_le_add ih (step s α hα))
  simpa only [Finset.piecewise_univ, Finset.card_univ] using chain Finset.univ

theorem residue_bounds_piecewise (hP : ∀ᶠ i in (R.U : Filter ℕ), P i ∈ R.exists_group_factorization i) (hg : W.Num_100 𝔖 P)
    (hz : ∀ α, Tow_100 R 𝔖 (z α)) (o : σ → Fin R.n) (k : σ → ℕ) (h : ∀ s : Finset σ, R.prime_residue_bounds (s.piecewise C A) z)
    (hc : ∀ α, R.SubmodulePreorder (fun i => P i ^ k α) (A α) (C α)) {b δ e : ℝ} (hk : ∀ α, (k α : ℝ) ≤ b) (prime_bound_le : 0 ≤ δ)
    (hδ : (32 * R.n * b + 64 * R.n ^ 2) * W.determinant_product_equations_of_fintype ≤ δ ^ 2) (he0 : 0 ≤ e)
    (he : 8 * δ * √(Fintype.card σ * (b ^ 2 * W.determinant_product_equations_of_fintype)) + 4 * δ ^ 2 ≤ e ^ 2) :
    dist (W.ν (.fin P) (W.K A (indexed_coordinate_pair_weight o fun α => k α))) (W.ν (.fin P) (W.K C (indexed_coordinate_pair_weight o fun α => k α))) ≤
      Fintype.card σ * e := by
  refine valuation_distance_of_piecewise_bounds W _ fun s α hα => le_of_sq_le_sq (le_trans ?_ he) he0
  have h' := h (insert α s)
  rw [Finset.piecewise_insert] at h' ⊢
  refine prime_residue_update_bound W hP hg hz o k (h s) h' ?_ prime_bound_le (le_trans ?_ hδ)
    (Real.le_sqrt_of_sq_le (coordinate_weight_norm_sq_le W (.invariant_siegel_family_of_specialization (h s)) o hk))
  · rw [Finset.piecewise_eq_of_notMem _ _ _ hα]
    exact hc α
  · have := cardinality_bound_nonneg W
    gcongr
    exact hk α

theorem eventually_exists_quadratic_slack (c c' : ℝ) {M η : ℝ} (hM : 0 ≤ M) (hη : 0 < η) :
    ∀ᶠ r : ℕ in atTop, ∃ δ, 0 ≤ δ ∧ c * r + c' ≤ δ ^ 2 ∧ 8 * δ * (M * r) + 4 * δ ^ 2 ≤ (η * r) ^ 2 := by
  set θ := min 1 (η ^ 2 / (8 * M + 4)) with hθ
  have exists_theta_ne_zero : 0 < θ := by positivity
  have h_le_4518 : θ ≤ 1 := min_le_left _ _
  have h_le_8328 : θ * (8 * M + 4) ≤ η ^ 2 := (le_div_iff₀ (by positivity)).1 (min_le_right _ _)
  filter_upwards [tendsto_natCast_atTop_atTop.eventually_ge_atTop (1 : ℝ),
    tendsto_natCast_atTop_atTop.eventually_ge_atTop ((|c| + |c'|) / θ ^ 2)] with r h1 hr
  rw [div_le_iff₀ (by positivity)] at hr
  refine ⟨θ * r, by positivity, ?_, ?_⟩
  · have hc' : c' ≤ |c'| * r := (le_abs_self c').trans (le_mul_of_one_le_right (abs_nonneg _) h1)
    calc c * r + c' ≤ |c| * r + |c'| * r := add_le_add (by gcongr; exact le_abs_self c) hc'
      _ = (|c| + |c'|) * r := by ring
      _ ≤ r * θ ^ 2 * r := by gcongr
      _ = (θ * r) ^ 2 := by ring
  · calc 8 * (θ * r) * (M * r) + 4 * (θ * r) ^ 2 = θ * (8 * M + 4 * θ) * r ^ 2 := by ring
      _ ≤ θ * (8 * M + 4 * 1) * r ^ 2 := by gcongr
      _ ≤ η ^ 2 * r ^ 2 := by rw [mul_one]; gcongr
      _ = (η * r) ^ 2 := by ring

end Ari_102.number_field_zeta_condition.FiniteSetMeasure
