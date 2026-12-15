module

public import P.ExistsNonzeroWeightedFiber_M62443
import P.WeightedSumOnCountFibre_M13762

@[expose] public section

open Finset
noncomputable section
namespace Ari_102.FiniteConfigurations.FiniteConfigurations_2
variable {V M : Type} {X : V → Type} [Fintype V] [DecidableEq V] [∀ v, Fintype (X v)] [Fintype M] [DecidableEq M]

set_option linter.unusedSectionVars false

theorem ite_congr_of_iff {α : Type} {p q : Prop} {_ : Decidable p} {_ : Decidable q} (h : p ↔ q) {a b : α} :
    ite p a b = ite q a b := if_congr h rfl rfl

theorem of_ite_ne_zero {p : Prop} {_ : Decidable p} {a : ℚ} (h : ite p a 0 ≠ 0) : p := (ite_ne_right_iff.1 h).1

def curve_chart_of_generic_point (b : ∀ v, X v → Bool) (o : V) (S : Finset V) (m₀ : M) (T : (∀ v, X v) → ℚ) (z : ∀ v, X v × M) : ℚ :=
  T (fun v => (z v).1) * if b o (z o).1 then finite_product_integrality S fun v => (z v).2 else if ∀ v, (z v).2 = m₀ then 1 else 0

private def valuation_chart_of_transcendental {A : Type} {n : ℕ} (b : A → Bool) (a : Fin n → A) : Finset (Fin n) := {i | b (a i)}

private theorem valuation_chart_eq_true_branch {A : Type} [Fintype A] {n : ℕ} (b : A → Bool) (a : Fin n → A) :
    #(valuation_chart_of_transcendental b a) = lie_102 b a true := by
  unfold valuation_chart_of_transcendental lie_102
  congr

private theorem exists_finset_encoder_decoder (m₀ : M) (n n₁ : ℕ) :
    ∃ (enc : Finset (Fin n) → (Fin n → M) → Fin n₁ → M) (dec : Finset (Fin n) → (Fin n₁ → M) → Fin n → M),
      ∀ P, #P = n₁ → (∀ μ μ', enc P μ = enc P μ' ↔ ∀ i ∈ P, μ i = μ' i) ∧
        (∀ ν ν', (∀ i ∈ P, dec P ν i = dec P ν' i) ↔ ν = ν') ∧ ∀ ν, ∀ i ∉ P, dec P ν i = m₀ := by
  refine ⟨fun P μ k => if h : #P = n₁ then μ ((P.equivFinOfCardEq h).symm k) else m₀,
    fun P ν i => if h : #P = n₁ ∧ i ∈ P then ν (P.equivFinOfCardEq h.1 ⟨i, h.2⟩) else m₀,
    fun P hP => ⟨fun μ μ' => ?_, fun ν ν' => ⟨fun h => funext fun k => ?_, ?_⟩, fun ν i hi => by simp [hi]⟩⟩
  · simp only [hP, dite_true, funext_iff]
    exact ⟨fun h i hi => by simpa using h (P.equivFinOfCardEq hP ⟨i, hi⟩), fun h k => h _ (Subtype.prop _)⟩
  · simpa [hP] using h _ ((P.equivFinOfCardEq hP).symm k).2
  · rintro rfl _ _
    rfl

variable {b : ∀ v, X v → Bool} {o : V} {S : Finset V} {m₀ : M} {T : (∀ v, X v) → ℚ} {n : ℕ}

private theorem exists_common_valuation_chart (z : ∀ v, Fin n → X v × M) :
    exists_uniform_valuation_bound_of_is_algebraic n (curve_chart_of_generic_point b o S m₀ T) z = exists_uniform_valuation_bound_of_is_algebraic n T (fun v i => (z v i).1) *
      if (∀ u ∈ S, ∀ v ∈ S, ∀ i ∈ valuation_chart_of_transcendental (b o) fun i => (z o i).1, (z u i).2 = (z v i).2) ∧
        ∀ v, ∀ i ∉ valuation_chart_of_transcendental (b o) fun i => (z o i).1, (z v i).2 = m₀ then 1 else 0 := by
  simp only [exists_uniform_valuation_bound_of_is_algebraic, curve_chart_of_generic_point, prod_mul_distrib]
  congr 1
  split_ifs with h
  · refine prod_eq_one fun i _ => ?_
    by_cases hi : b o (z o i).1 = true
    · rw [ite_eq_left hi, finite_product_integrality, ite_eq_left fun u hu v wed_100 => h.1 u hu v wed_100 i (by simp [valuation_chart_of_transcendental, hi])]
    · rw [ite_eq_right hi, ite_eq_left fun v => h.2 v i (by simp [valuation_chart_of_transcendental, hi])]
  · by_contra eva_108
    have h1 := fun i => prod_ne_zero_iff.1 eva_108 i (mem_univ i)
    refine h ⟨fun u hu v wed_100 i hi => ?_, fun v i hi => ?_⟩
    · have h2 := h1 i
      rw [ite_eq_left (by simpa [valuation_chart_of_transcendental] using hi), finite_product_integrality] at h2
      exact of_ite_ne_zero h2 u hu v wed_100
    · have h2 := h1 i
      rw [ite_eq_right (by simpa [valuation_chart_of_transcendental] using hi)] at h2
      exact of_ite_ne_zero h2 v

private theorem valuation_chart_eq (hb : ∀ x, T x ≠ 0 → ∀ v, b v (x v) = b o (x o)) {x : ∀ v, Fin n → X v}
    (hx : exists_uniform_valuation_bound_of_is_algebraic n T x ≠ 0) (v : V) : valuation_chart_of_transcendental (b v) (x v) = valuation_chart_of_transcendental (b o) (x o) :=
  filter_congr fun i _ => by rw [hb _ (prod_ne_zero_iff.1 hx i (mem_univ i)) v]

private theorem sum_weights_with_offset (wt : ∀ v, X v → ℝ) (c : ℝ) (x : ∀ v, Fin n → X v) :
    ∑ v, ∑ i, (wt v (x v i) + if v = o ∧ b v (x v i) then c else 0) =
      ∑ v, ∑ i, wt v (x v i) + #(valuation_chart_of_transcendental (b o) (x o)) * c := by
  simp only [sum_add_distrib]
  congr 1
  rw [sum_eq_single o (fun v _ wed_100 => by simp [wed_100]) (by simp)]
  simp [valuation_chart_of_transcendental, ← sum_filter]

theorem curve_chart_ne_zero (h0 : T ≠ 0) : curve_chart_of_generic_point b o S m₀ T ≠ 0 := by
  obtain ⟨x, hx⟩ := Function.ne_iff.1 h0
  exact Function.ne_iff.2 ⟨fun v => (x v, m₀), by simpa [curve_chart_of_generic_point, finite_product_integrality] using hx⟩

private theorem log_card_fin_fun_1 (n₁ : ℕ) :
    Real.log (Fintype.card (Fin n₁ → M)) = n₁ * Real.log (Fintype.card M) := by simp

private theorem weighted_tensor_size_perturbation (φ : BoundedTensorFunctional V) (h0 : T ≠ 0) (hb : ∀ x, T x ≠ 0 → ∀ v, b v (x v) = b o (x o))
    (wt : ∀ v, X v → ℝ) :
    φ.weighted_tensor_size (curve_chart_of_generic_point b o S m₀ T) (fun v a => wt v a.1) ≤
      φ.weighted_tensor_size T fun v a => wt v a + if v = o ∧ b v a then φ.g S * Real.log (Fintype.card M) else 0 := by
  have : Nonempty M := ⟨m₀⟩
  refine φ.weighted_slope_le_of_fiber_bounds (curve_chart_ne_zero h0) fun n σ hp => ?_
  obtain ⟨z, hz⟩ := Function.ne_iff.1 hp
  have hσ := counts_eq_of_weighted_sum_ne_zero hz
  set τ : ∀ v, X v → ℕ := fun v => lie_102 Prod.fst (z v)
  set n₁ := #(valuation_chart_of_transcendental (b o) fun i => (z o i).1) with hn₁
  obtain ⟨enc, _, h_loc_4981⟩ := exists_finset_encoder_decoder m₀ n n₁
  have shear_error_le_max (x : ∀ v, Fin n → X v × M) (hx : ∀ v, lie_102 (fun a => a) (x v) = σ v) :
      weighted_sum_on_count_fibre (fun _ a => a) T n τ (fun v i => (x v i).1) = exists_uniform_valuation_bound_of_is_algebraic n T fun v i => (x v i).1 :=
    weighted_sum_on_count_fibre_eq _ _ fun v => embedding_bound_congr Prod.fst ((hx v).trans (hσ v).symm)
  have hτ : weighted_sum_on_count_fibre (fun _ a => a) T n τ (fun v i => (z v i).1) ≠ 0 := by
    have h1 := nonzero_of_weighted_fibre_sum_ne_zero hz
    rw [exists_common_valuation_chart] at h1
    exact shear_error_le_max z hσ ▸ left_ne_zero_of_mul h1
  have hτ' : weighted_sum_on_count_fibre (fun _ a => a) T n τ ≠ 0 := Function.ne_iff.2 ⟨_, hτ⟩
  have hres : tensor_comparison (weighted_sum_on_count_fibre (fun _ a => a) (curve_chart_of_generic_point b o S m₀ T) n σ)
      (exists_bounded_integer_kernel_generators (weighted_sum_on_count_fibre (fun _ a => a) T n τ) (finite_product_integrality (A := Fin n₁ → M) S)) := by
    refine tensor_comparison_of_local_support (fun v a => (fun i => (a i).1, enc (valuation_chart_of_transcendental (b v) fun i => (a i).1) fun i => (a i).2))
      (fun v a => lie_102 (fun a => a) a = σ v ∧ ∀ i ∉ valuation_chart_of_transcendental (b v) fun i => (a i).1, (a i).2 = m₀)
      (fun x hx => ?_) fun x hx => ?_
    · rw [weighted_sum_on_count_fibre_eq _ _ fun v => (hx v).1, exists_common_valuation_chart, exists_bounded_integer_kernel_generators, shear_error_le_max x fun v => (hx v).1]
      refine mul_eq_mul_left_iff.2 (or_iff_not_imp_right.2 fun eva_108 => ?_)
      have hm := valuation_chart_eq hb eva_108
      have hcard : #(valuation_chart_of_transcendental (b o) fun i => (x o i).1) = n₁ := by
        rw [hn₁, valuation_chart_eq_true_branch, valuation_chart_eq_true_branch]
        exact congrFun (embedding_bound_congr (fun a : X o × M => b o a.1) ((hx o).1.trans (hσ o).symm)) true
      simp only [finite_product_integrality, hm, (h_loc_4981 _ hcard).1]
      exact ite_congr_of_iff (and_iff_left fun v => hm v ▸ (hx v).2)
    · by_contra eva_108
      have h1 := nonzero_of_weighted_fibre_sum_ne_zero eva_108
      rw [exists_common_valuation_chart] at h1
      exact hx fun v => ⟨counts_eq_of_weighted_sum_ne_zero eva_108 v, valuation_chart_eq hb (left_ne_zero_of_mul h1) v ▸
        (ite_ne_right_iff.1 (right_ne_zero_of_mul h1)).1.2 v⟩
  have h1 := φ.mono hres hp
  have h2 := φ.weighted_degree_sum_le (fun _ a => a)
    (fun v a => wt v a + if v = o ∧ b v a then φ.g S * Real.log (Fintype.card M) else 0) T n τ hτ'
  rw [φ.unit S hτ', log_card_fin_fun_1] at h1
  rw [weighted_count_eq_sum _ (counts_eq_of_weighted_sum_ne_zero hτ), sum_weights_with_offset] at h2
  rw [weighted_count_eq_sum _ hσ]
  linarith

private theorem weighted_tensor_size_chart_bound (φ : BoundedTensorFunctional V) (h0 : T ≠ 0) (hb : ∀ x, T x ≠ 0 → ∀ v, b v (x v) = b o (x o))
    (wt : ∀ v, X v → ℝ) :
    (φ.weighted_tensor_size T fun v a => wt v a + if v = o ∧ b v a then φ.g S * Real.log (Fintype.card M) else 0) ≤
      φ.weighted_tensor_size (curve_chart_of_generic_point b o S m₀ T) fun v a => wt v a.1 := by
  have : Nonempty M := ⟨m₀⟩
  refine φ.weighted_slope_le_of_fiber_bounds h0 fun n τ hp => ?_
  obtain ⟨z, hz⟩ := Function.ne_iff.1 hp
  have hτ := counts_eq_of_weighted_sum_ne_zero hz
  set n₁ := #(valuation_chart_of_transcendental (b o) (z o)) with hn₁
  obtain ⟨_, dec, h_loc_4981⟩ := exists_finset_encoder_decoder m₀ n n₁
  have h1 := φ.unit (M := Fin n₁ → M) S hp
  have h2 := φ.weight_bound_of_support (T := curve_chart_of_generic_point b o S m₀ T) (wt := fun v a => wt v a.1) (w := weighted_degree_sum wt τ)
    (R := exists_bounded_integer_kernel_generators (weighted_sum_on_count_fibre (fun _ a => a) T n τ) (finite_product_integrality (A := Fin n₁ → M) S))
    (fun v a i => (a.1 i, dec (valuation_chart_of_transcendental (b v) a.1) a.2 i)) (fun v a => lie_102 (fun a => a) a.1 = τ v)
    (fun x hx => ?_) (fun x hx => by rw [exists_bounded_integer_kernel_generators, weighted_sum_eq_zero_of_count_ne _ T hx, zero_mul])
    (fun x hx => (weighted_count_eq_sum wt hx).le) (siegel_product_ne_zero hp (finite_assignment_bound S))
  · rw [log_card_fin_fun_1] at h1
    rw [weighted_count_eq_sum _ hτ, sum_weights_with_offset, ← weighted_count_eq_sum wt hτ]
    linarith
  · rw [exists_bounded_integer_kernel_generators, weighted_sum_on_count_fibre_eq _ T hx, exists_common_valuation_chart]
    refine mul_eq_mul_left_iff.2 (or_iff_not_imp_right.2 fun eva_108 => ?_)
    have hm := valuation_chart_eq hb eva_108
    have hcard : #(valuation_chart_of_transcendental (b o) (x o).1) = n₁ := by
      refine Eq.trans ?_ hn₁.symm
      rw [valuation_chart_eq_true_branch, valuation_chart_eq_true_branch, embedding_bound_congr (b o) ((hx o).trans (hτ o).symm)]
    simp only [finite_product_integrality, hm, (h_loc_4981 _ hcard).2.1]
    exact ite_congr_of_iff (and_iff_left fun v => (h_loc_4981 _ hcard).2.2 _).symm

theorem weighted_tensor_size_reweight (φ : BoundedTensorFunctional V) (h0 : T ≠ 0) (hb : ∀ x, T x ≠ 0 → ∀ v, b v (x v) = b o (x o))
    (wt : ∀ v, X v → ℝ) :
    φ.weighted_tensor_size (curve_chart_of_generic_point b o S m₀ T) (fun v a => wt v a.1) =
      φ.weighted_tensor_size T fun v a => wt v a + if v = o ∧ b v a then φ.g S * Real.log (Fintype.card M) else 0 :=
  le_antisymm (weighted_tensor_size_perturbation φ h0 hb wt) (weighted_tensor_size_chart_bound φ h0 hb wt)

end Ari_102.FiniteConfigurations.FiniteConfigurations_2
