module

public import P.ExistsNonzeroWeightedFiber_M62443
import P.WeightedSumOnCountFibre_M13762

@[expose] public section

open Finset
noncomputable section
namespace Ari_102.FiniteConfigurations.FiniteConfigurations_2
variable {V M : Type} {X : V → Type} [Fintype V] [DecidableEq V] [∀ v, Fintype (X v)] [Fintype M]
  [DecidableEq M]

set_option linter.unusedSectionVars false

theorem ite_congr_of_iff {α : Type} {p q : Prop} {_ : Decidable p} {_ : Decidable q} (h : p ↔ q) {a b : α} :
    ite p a b = ite q a b :=
  if_congr h rfl rfl

theorem of_ite_ne_zero {p : Prop} {_ : Decidable p} {a : ℚ} (h : ite p a 0 ≠ 0) : p :=
  (ite_ne_right_iff.1 h).1

def curve_chart_of_generic_point (b : ∀ v, X v → Bool) (o : V) (S : Finset V) (m₀ : M) (T : (∀ v, X v) → ℚ)
    (z : ∀ v, X v × M) : ℚ :=
  T (fun v => (z v).1) * if b o (z o).1 then finite_product_integrality S fun v => (z v).2 else
    if ∀ v, (z v).2 = m₀ then 1 else 0

private def valuation_chart_of_transcendental {A : Type} {n : ℕ} (b : A → Bool) (a : Fin n → A) : Finset (Fin n) :=
  {i | b (a i)}

private theorem exists_finset_encoder_decoder (m₀ : M) (n n₁ : ℕ) :
    ∃ (enc : Finset (Fin n) → (Fin n → M) → Fin n₁ → M)
      (dec : Finset (Fin n) → (Fin n₁ → M) → Fin n → M),
      ∀ P, #P = n₁ → (∀ μ μ', enc P μ = enc P μ' ↔ ∀ i ∈ P, μ i = μ' i) ∧
        (∀ ν ν', (∀ i ∈ P, dec P ν i = dec P ν' i) ↔ ν = ν') ∧ ∀ ν, ∀ i ∉ P, dec P ν i = m₀ := by
  classical
  refine ⟨fun P μ j => if h : #P = n₁ then μ ((P.equivFinOfCardEq h).symm j) else m₀,
    fun P ν i => if h : #P = n₁ then (if hi : i ∈ P then ν (P.equivFinOfCardEq h ⟨i, hi⟩) else m₀)
      else m₀, fun P hP => ?_⟩
  simp only [dif_pos hP, funext_iff]
  refine ⟨fun μ μ' => ⟨fun h i hi => by simpa using h (P.equivFinOfCardEq hP ⟨i, hi⟩),
    fun h j => h _ ((P.equivFinOfCardEq hP).symm j).2⟩, fun ν ν' => ⟨fun h j => ?_,
    fun h i _ => by simp [h]⟩, fun ν i hi => by simp [hi]⟩
  simpa using h _ ((P.equivFinOfCardEq hP).symm j).2

variable {b : ∀ v, X v → Bool} {o : V} {S : Finset V} {m₀ : M} {T : (∀ v, X v) → ℚ} {n : ℕ}

private theorem exists_common_valuation_chart (z : ∀ v, Fin n → X v × M) :
    exists_uniform_valuation_bound_of_is_algebraic n (curve_chart_of_generic_point b o S m₀ T) z = exists_uniform_valuation_bound_of_is_algebraic n T (fun v i => (z v i).1) *
      if (∀ u ∈ S, ∀ v ∈ S, ∀ i ∈ valuation_chart_of_transcendental (b o) fun i => (z o i).1, (z u i).2 = (z v i).2) ∧
        ∀ v, ∀ i ∉ valuation_chart_of_transcendental (b o) fun i => (z o i).1, (z v i).2 = m₀ then 1 else 0 := by
  simp only [exists_uniform_valuation_bound_of_is_algebraic, curve_chart_of_generic_point, finite_product_integrality, prod_mul_distrib, valuation_chart_of_transcendental, mem_filter, mem_univ, true_and]
  congr 1
  split_ifs with hc
  · refine prod_eq_one fun i _ => ?_
    by_cases hi : b o (z o i).1
    · rw [ite_eq_left hi]; exact ite_eq_left fun u hu v wed_100 => hc.1 u hu v wed_100 i hi
    · rw [ite_eq_right hi]; exact ite_eq_left fun v => hc.2 v i hi
  · by_contra h
    have h' := fun i => prod_ne_zero_iff.1 h i (mem_univ i)
    refine hc ⟨fun u hu v wed_100 i hi => ?_, fun v i hi => ?_⟩
    · have := h' i; rw [ite_eq_left hi] at this; exact of_ite_ne_zero this u hu v wed_100
    · have := h' i; rw [ite_eq_right hi] at this; exact of_ite_ne_zero this v

private theorem valuation_chart_eq (hb : ∀ x, T x ≠ 0 → ∀ v, b v (x v) = b o (x o)) {x : ∀ v, Fin n → X v}
    (hx : exists_uniform_valuation_bound_of_is_algebraic n T x ≠ 0) (v : V) : valuation_chart_of_transcendental (b v) (x v) = valuation_chart_of_transcendental (b o) (x o) := by
  unfold valuation_chart_of_transcendental
  exact filter_congr fun i _ => by rw [hb _ (prod_ne_zero_iff.1 hx i (mem_univ i)) v]

private theorem weighted_degree_sum_update (φ : BoundedTensorFunctional V) (wt : ∀ v, X v → ℝ) {τ : ∀ v, X v → ℕ}
    {x : ∀ v, Fin n → X v} (h : ∀ v, lie_102 (fun a => a) (x v) = τ v) :
    weighted_degree_sum (fun v a => wt v a + if v = o ∧ b v a then φ.g S * Real.log (Fintype.card M) else 0) τ =
      weighted_degree_sum wt τ + #(valuation_chart_of_transcendental (b o) (x o)) * (φ.g S * Real.log (Fintype.card M)) := by
  rw [weighted_count_eq_sum _ h, weighted_count_eq_sum _ h]
  simp only [sum_add_distrib]
  congr 1
  rw [sum_eq_single o (fun v _ wed_100 => by simp [wed_100]) (by simp)]
  simp [valuation_chart_of_transcendental, ← sum_filter]

private theorem valuation_kernel_generator [Nonempty M] (φ : BoundedTensorFunctional V) {Y : V → Type} [∀ v, Fintype (Y v)]
    {R : (∀ v, Y v) → ℚ} (h : R ≠ 0) (k : ℕ) : φ.val (exists_bounded_integer_kernel_generators R (finite_product_integrality (A := Fin k → M) S)) =
      φ.val R + k * (φ.g S * Real.log (Fintype.card M)) := by
  rw [φ.unit S h, Fintype.card_fun, Fintype.card_fin, Nat.cast_pow, Real.log_pow]; ring

private theorem valuation_chart_card_eq {A B : Type} [Fintype A] [Fintype B] (f : A → B) (c : B → Bool)
    {a a' : Fin n → A} (h : lie_102 (fun x => x) a = lie_102 (fun x => x) a') :
    #(valuation_chart_of_transcendental c fun i => f (a i)) = #(valuation_chart_of_transcendental c fun i => f (a' i)) := by
  have := congrFun (embedding_bound_congr (fun x => c (f x)) h) true
  unfold lie_102 at this; unfold valuation_chart_of_transcendental; convert this

theorem curve_chart_ne_zero (h0 : T ≠ 0) : curve_chart_of_generic_point b o S m₀ T ≠ 0 := by
  obtain ⟨x, hx⟩ := Function.ne_iff.1 h0
  exact Function.ne_iff.2 ⟨fun v => (x v, m₀), by simpa [curve_chart_of_generic_point, finite_product_integrality] using hx⟩

theorem weighted_tensor_size_reweight (φ : BoundedTensorFunctional V) (h0 : T ≠ 0) (hb : ∀ x, T x ≠ 0 → ∀ v, b v (x v) = b o (x o))
    (wt : ∀ v, X v → ℝ) :
    φ.weighted_tensor_size (curve_chart_of_generic_point b o S m₀ T) (fun v a => wt v a.1) =
      φ.weighted_tensor_size T fun v a => wt v a + if v = o ∧ b v a then φ.g S * Real.log (Fintype.card M)
        else 0 := by
  classical
  haveI : Nonempty M := ⟨m₀⟩
  refine le_antisymm (φ.weighted_slope_le_of_fiber_bounds (curve_chart_ne_zero h0) fun n σ hσ => ?_)
    (φ.weighted_slope_le_of_fiber_bounds h0 fun n τ hτ => ?_)
  · obtain ⟨z, hz⟩ := Function.ne_iff.1 hσ
    have hzt := counts_eq_of_weighted_sum_ne_zero hz
    have hx : ∀ v, lie_102 (fun a => a) (fun i => (z v i).1) = lie_102 Prod.fst (z v) := fun _ => rfl
    rw [weighted_sum_on_count_fibre_eq _ _ hzt, exists_common_valuation_chart] at hz
    have hK : weighted_sum_on_count_fibre (fun _ a => a) T n (fun v => lie_102 Prod.fst (z v)) ≠ 0 :=
      Function.ne_iff.2 ⟨_, by rw [weighted_sum_on_count_fibre_eq _ _ hx]; exact left_ne_zero_of_mul hz⟩
    obtain ⟨enc, dec, h_loc_4981⟩ := exists_finset_encoder_decoder m₀ n #(valuation_chart_of_transcendental (b o) fun i => (z o i).1)
    have := φ.mono (tensor_comparison_of_local_support (R := weighted_sum_on_count_fibre (fun _ a => a) (curve_chart_of_generic_point b o S m₀ T) n σ)
      (T := exists_bounded_integer_kernel_generators (weighted_sum_on_count_fibre (fun _ a => a) T n fun v => lie_102 Prod.fst (z v)) (finite_product_integrality (A := Fin _ → M) S))
      (fun v a => (fun i => (a i).1, enc (valuation_chart_of_transcendental (b v) fun i => (a i).1) fun i => (a i).2))
      (fun v a => lie_102 (fun a => a) a = σ v ∧ ∀ i ∉ valuation_chart_of_transcendental (b v) (fun i => (a i).1), (a i).2 = m₀)
      (fun y hy => ?hR) (fun y hy => ?hlo_118)) hσ
    case hR =>
      simp only [exists_bounded_integer_kernel_generators]
      rw [weighted_sum_on_count_fibre_eq _ _ fun v => (hy v).1, exists_common_valuation_chart,
        weighted_sum_on_count_fibre_eq (fun _ a => a) T (z := fun v i => (y v i).1)
          fun v => embedding_bound_congr Prod.fst ((hy v).1.trans (hzt v).symm)]
      refine mul_eq_mul_left_iff.2 (or_iff_not_imp_right.2 fun h_ne_zero_346 => ?_)
      have hm := valuation_chart_eq hb h_ne_zero_346
      have hc := h_loc_4981 _ (valuation_chart_card_eq Prod.fst (b o) ((hy o).1.trans (hzt o).symm))
      unfold finite_product_integrality; beta_reduce
      refine ite_congr_of_iff ⟨fun h u hu v wed_100 => ?_, fun h => ⟨fun u hu v wed_100 => ?_,
        fun v i hi => (hy v).2 i (by rwa [hm v])⟩⟩
      · rw [hm u, hm v]; exact (hc.1 _ _).2 (h.1 u hu v wed_100)
      · have := h u hu v wed_100; rw [hm u, hm v] at this; exact (hc.1 _ _).1 this
    case hlo_118 =>
      by_cases ht : ∀ v, lie_102 (fun a => a) (y v) = σ v
      · rw [weighted_sum_on_count_fibre_eq _ _ ht, exists_common_valuation_chart]
        by_cases h_ne_zero_346 : exists_uniform_valuation_bound_of_is_algebraic n T (fun v i => (y v i).1) = 0
        · rw [h_ne_zero_346, zero_mul]
        refine mul_eq_zero_of_right _ (ite_eq_right fun h => hy fun v => ⟨ht v, fun i hi => ?_⟩)
        exact h.2 v i (by rwa [← valuation_chart_eq hb h_ne_zero_346 v])
      · exact weighted_sum_eq_zero_of_count_ne _ _ ht
    refine le_trans ?_ (φ.weighted_degree_sum_le (fun _ a => a) _ T n _ hK)
    rw [valuation_kernel_generator φ hK] at this
    rw [weighted_degree_sum_update φ wt hx, weighted_count_eq_sum _ hzt, weighted_count_eq_sum wt hx]
    linarith
  · obtain ⟨z, hz⟩ := Function.ne_iff.1 hτ
    have hzt := counts_eq_of_weighted_sum_ne_zero hz
    obtain ⟨enc, dec, h_loc_4981⟩ := exists_finset_encoder_decoder m₀ n #(valuation_chart_of_transcendental (b o) (z o))
    refine Eq.trans_le ?eq (φ.weight_bound_of_support
      (R := exists_bounded_integer_kernel_generators (weighted_sum_on_count_fibre (fun _ a => a) T n τ) (finite_product_integrality (A := Fin #(valuation_chart_of_transcendental (b o) (z o)) → M) S))
      (fun v a i => (a.1 i, dec (valuation_chart_of_transcendental (b v) a.1) a.2 i)) (fun v a => lie_102 (fun a => a) a.1 = τ v)
      (fun x hx => ?hR) (fun x hx => ?hlo_118) (fun x hx => (weighted_count_eq_sum wt hx).le)
      (siegel_product_ne_zero hτ (finite_assignment_bound S)))
    case eq => rw [weighted_degree_sum_update φ wt hzt, valuation_kernel_generator φ hτ]; ring
    case hR =>
      simp only [exists_bounded_integer_kernel_generators]
      rw [weighted_sum_on_count_fibre_eq _ _ hx, exists_common_valuation_chart]
      dsimp only
      refine mul_eq_mul_left_iff.2 (or_iff_not_imp_right.2 fun h0x => ?_)
      have hm := valuation_chart_eq hb h0x
      have hc := h_loc_4981 _ (valuation_chart_card_eq (fun a => a) (b o) (Eq.trans (hx o) (hzt o).symm))
      unfold finite_product_integrality; beta_reduce
      refine ite_congr_of_iff ⟨fun h => ⟨fun u hu v wed_100 i _ => by rw [hm u, hm v, h u hu v wed_100],
        fun v i hi => by rw [hm v]; exact hc.2.2 _ i hi⟩, fun h u hu v wed_100 => (hc.2.1 _ _).1 ?_⟩
      intro i hi
      have := h.1 u hu v wed_100 i hi
      rwa [hm u, hm v] at this
    case hlo_118 =>
      simp only [exists_bounded_integer_kernel_generators]
      rw [weighted_sum_eq_zero_of_count_ne _ _ hx, zero_mul]

end Ari_102.FiniteConfigurations.FiniteConfigurations_2
