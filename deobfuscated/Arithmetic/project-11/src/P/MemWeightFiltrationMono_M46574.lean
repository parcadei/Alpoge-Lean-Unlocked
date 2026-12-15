import P.WeightedSubmoduleMemIff_M05615
import P.RelationWeightBound_M51915
import P.WittCoefficientConditionOfVariables_M35661
import P.MapAevalInt_M76538
import P.WeightedHomogeneousRenamedWittPolynomi_M93719
import P.WeightSingle_M81211

open scoped NNReal BigOperators
noncomputable section
namespace ExplicitBounds_1.polynomial_lifting_property
open Ari_102 Ari_102.Pri_101.PolynomialElimination_2 MvPolynomial

variable {ι κ φ : Type} {n s k : ℕ}

section
variable {p : ℕ} [Fact p.Prime] {K : Type} [Field K] {m : ℕ} {τ : ι → ℝ}

private theorem mem_weight_filtration_mono_2 {L : Type} {dep : L → ℕ} {ω : L → ℝ} {x y : ℝ} (h : x ≤ y) :
    weight_filtration_1 p dep K ω x ≤ weight_filtration_1 p dep K ω y :=
  fun _ hQ => mem_iff_support_weight_le.2 fun a ha => (mem_iff_support_weight_le.1 hQ a ha).trans h

omit [Fact p.Prime] in
private theorem map_mem_of_support_monomials_mem {L A : Type} [CommRing A] [Algebra K A]
    (ψ : MvPolynomial L K →ₐ[K] A) {Z : Submodule K A} {B : MvPolynomial L K}
    (h : ∀ a ∈ B.support, ψ (monomial a 1) ∈ Z) : ψ B ∈ Z := by
  rw [B.as_sum, map_sum]
  refine Z.sum_mem fun a ha => ?_
  rw [← mul_one (B.coeff a), ← smul_eq_mul, ← smul_monomial, map_smul]
  exact Z.smul_mem _ (h a ha)

private theorem scaled_weight_mul_pow {L : Type} (v : RelationTerm fun _ : L => m + 1) :
    exists_monic_division_degree_bound p v * (p : ℝ) ^ m = (p : ℝ) ^ v.1.2 := by
  have hp : (p : ℝ) ≠ 0 := Nat.cast_ne_zero.2 (Fact.out : p.Prime).ne_zero
  rw [exists_monic_division_degree_bound]
  field_simp
  ring

private theorem variable_weight_eq_pow_ratio {L : Type} (v : RelationTerm fun _ : L => m + 1) :
    exists_monic_division_degree_bound p v = (p : ℝ) ^ v.1.2 / (p : ℝ) ^ m :=
  eq_div_of_mul_eq (pow_pos (Nat.cast_pos.2 (Fact.out : p.Prime).pos) m).ne' (scaled_weight_mul_pow v)

omit [Fact p.Prime] in
private theorem constant_label_weight {L : Type} {dep : L → ℕ} (c : ℝ) (a : Mat_100 dep) :
    finrank_adjoin_le_card_of_galois_labels p (fun _ => c) a = c * finrank_adjoin_le_card_of_galois_labels p 1 a := by
  simp only [finrank_adjoin_le_card_of_galois_labels, Finsupp.weight_apply, Finsupp.sum, Finset.mul_sum, Pi.one_apply, nsmul_eq_mul]
  exact Finset.sum_congr rfl fun _ _ => by ring

private theorem family_weight_mul_pow (a : Mat_100 fun _ : tower_index ι φ s => m + 1) :
    finrank_adjoin_le_card_of_galois_labels p (prime_family_weight (m + 1) k τ) a * (p : ℝ) ^ m = weighted_degree_1 p (m + 1) k τ a := by
  induction a using Finsupp.induction_linear with
  | zero => simp [finrank_adjoin_le_card_of_galois_labels, weighted_degree_1]
  | add a b ha hb => rw [support_partial_degree_add, add_mul, ha, hb, weighted_degree_1, weighted_degree_1,
      weighted_degree_1, map_add, Nat.cast_add]
  | single v c =>
    have e : prime_family_weight (m + 1) k τ v.1.1 = extended_weight_3 (m + 1) k τ v.1.1 := by
      rcases v.1.1 with l | l | l <;> simp [prime_family_weight, extended_weight_3]
    rw [MultivariatePolynomials_1.weight_single_1, weighted_degree_1, Finsupp.weight_single, mul_assoc, mul_assoc,
      scaled_weight_mul_pow, e, smul_eq_mul]
    push_cast
    rfl

private theorem mem_prime_filtration_iff {N : ℕ} {F : Pol_101 K fun _ : tower_index ι φ s => m + 1} :
    F ∈ weighted_polynomial_atlas_submodule p K (m + 1) k τ N ↔ F ∈ weight_filtration_1 p _ K (prime_family_weight (m + 1) k τ) (N / (p : ℝ) ^ m) := by
  have hp : (0 : ℝ) < (p : ℝ) ^ m := pow_pos (Nat.cast_pos.2 (Fact.out : p.Prime).pos) m
  refine forall₂_congr fun a _ => ?_
  change weighted_degree_1 p (m + 1) k τ a ≤ N ↔ finrank_adjoin_le_card_of_galois_labels p _ a ≤ _
  rw [le_div_iff₀ hp, family_weight_mul_pow, Nat.cast_le]

omit [Fact p.Prime] in
private theorem lift_mem_weighted_submodule {N : ℕ} {T : Pol_101 K fun _ : tower_index ι φ s => m + 1}
    (h : T ∈ tower_polynomial_subspace p K (m + 1) k τ N) :
    atlas_endomorphism K (m + 1) m.succ_pos T ∈ weighted_polynomial_atlas_submodule p K (m + 1) k τ N := by
  classical
  have key := (MultivariatePolynomial_2.weighted_polynomial_filtration_1 K fun v : RelationTerm (fun _ : tower_index ι φ s => m + 1) =>
      ((extended_weight_3 (m + 1) k τ v.1.1 * p ^ v.1.2 : ℕ) : ℤ)).eval_mem_complexity_filtration (MultivariatePolynomial_2.constant_mem_weight_zero_2 _)
    (fun v => ((extended_weight_3 (m + 1) k τ v.1.1 * p ^ v.1.2 : ℕ) : ℤ))
    (fun v => atlas_endomorphism K (m + 1) m.succ_pos (X v)) N T (fun v _ => by
      rw [atlas_endomorphism, aeval_X]
      split_ifs
      · exact MultivariatePolynomial_2.monotone_weight_filtration _ (Int.natCast_nonneg _) (MultivariatePolynomial_2.Mri_100.one _)
      · exact MultivariatePolynomial_2.variable_mem_weighted_polynomial_filtration _ v)
    fun a ha => by rw [MultivariatePolynomial_2.weight_int_cast]; exact congrArg _ (h ha)
  intro a ha
  have e : aeval (fun v => atlas_endomorphism K (m + 1) m.succ_pos (X v)) T =
      atlas_endomorphism K (m + 1) m.succ_pos T :=
    DFunLike.congr_fun (algHom_ext fun v => aeval_X _ v) T
  have := MultivariatePolynomial_2.mem_weight_filtration_iff_1.1 (e ▸ key) a ha
  rw [MultivariatePolynomial_2.weight_int_cast] at this
  exact Int.ofNat_le.1 this

private theorem coordinate_degree_le (n k : ℕ) (τ : ι → ℝ) (l : ι) (h : τ l ≤ 1 / 4) :
    weighted_coordinate_degree n k τ l ≤ (n + 1) * k ^ 2 := by
  rw [weighted_coordinate_degree, Nat.ceil_le, monomial_count_1]
  push_cast
  nlinarith [show (0 : ℝ) ≤ ((n : ℝ) + 1) * (k : ℝ) ^ 2 by positivity]

private theorem weighted_degree_le_mul {L : Type} (w : L → ℕ) (U : MvPolynomial L ℤ) (B : ℕ)
    (hw : ∀ l, w l ≤ B) : weighted_degree_2 w U ≤ U.totalDegree * B := by
  refine Finset.sup_le fun a ha => ?_
  calc Finsupp.weight w a = ∑ l ∈ a.support, a l * w l := by
        simp [Finsupp.weight_apply, Finsupp.sum]
    _ ≤ ∑ l ∈ a.support, a l * B := Finset.sum_le_sum fun l _ => Nat.mul_le_mul_left _ (hw l)
    _ = (∑ l ∈ a.support, a l) * B := (Finset.sum_mul ..).symm
    _ ≤ U.totalDegree * B := Nat.mul_le_mul_right _ (le_totalDegree ha)

private def homogeneous_weight (κ : Type) : κ ⊕ κ → ℝ := Sum.elim (fun _ => 0) fun _ => 1

private def universal_pair_lift (p : ℕ) [Fact p.Prime] (K : Type) [Field K] (m : ℕ) (κ : Type) :
    WittCoordinateLift p κ (Pol_101 K fun _ : κ ⊕ κ => m + 1) :=
  fun i => exists_universal_support_polynomial p _ K (.inl i) * exists_universal_support_polynomial p _ K (.inr i)

private theorem witt_product_coefficient_weight (ω : κ ⊕ κ → ℝ) (i : κ) {j : ℕ}
    (hj : j < m + 1) :
    IsWeightedHomogeneous (fun v : RelationTerm (fun _ : κ ⊕ κ => m + 1) => ω v.1.1 * exists_monic_division_degree_bound p v)
      ((universal_pair_lift p K m κ i).coeff j)
      ((ω (.inl i) + ω (.inr i)) * ((p : ℝ) ^ j / (p : ℝ) ^ m)) := by
  classical
  have hf : ∀ (b : Fin 2) (t : ℕ) (ht : t < m + 1),
      Function.uncurry ![(exists_universal_support_polynomial p (fun _ : κ ⊕ κ => m + 1) K (.inl i)).coeff,
        (exists_universal_support_polynomial p (fun _ : κ ⊕ κ => m + 1) K (.inr i)).coeff] (b, t) =
        X (⟨(![Sum.inl i, Sum.inr i] b, t), ht⟩ : RelationTerm fun _ : κ ⊕ κ => m + 1) := by
    intro b t ht
    fin_cases b <;> simp [exists_universal_support_polynomial, Nat.lt_succ_iff.1 ht] <;> rfl
  rw [universal_pair_lift, WittVector.mul_coeff, WittVector.peval, aeval_def, eval₂_eq]
  refine IsWeightedHomogeneous.sum _ _ _ fun d hd => ?_
  have hw := fun b => ExplicitBounds_1.weighted_support_eq_pow p j hd b
  have hle : ∀ x ∈ d.support, x.2 ≤ j := fun x hx =>
    not_lt.1 fun h => Finsupp.mem_support_iff.1 hx ((hw x.1).2 x.2 h)
  have hsum : ∀ b : Fin 2, ∑ t ∈ Finset.range (j + 1),
      d (b, t) • (ω (![Sum.inl i, Sum.inr i] b) * ((p : ℝ) ^ t / (p : ℝ) ^ m)) =
        ω (![Sum.inl i, Sum.inr i] b) * ((p : ℝ) ^ j / (p : ℝ) ^ m) := fun b => by
    have h := congrArg (Nat.cast : ℕ → ℝ) (hw b).1
    push_cast at h
    rw [← h, Finset.sum_div, Finset.mul_sum]
    exact Finset.sum_congr rfl fun t _ => by rw [nsmul_eq_mul]; ring
  have key : ∑ x ∈ d.support,
      d x • (ω (![Sum.inl i, Sum.inr i] x.1) * ((p : ℝ) ^ x.2 / (p : ℝ) ^ m)) =
        (ω (.inl i) + ω (.inr i)) * ((p : ℝ) ^ j / (p : ℝ) ^ m) := by
    rw [Finset.sum_subset (s₂ := Finset.univ ×ˢ Finset.range (j + 1))
      (fun x hx => Finset.mem_product.2 ⟨Finset.mem_univ _, Finset.mem_range.2
        (Nat.lt_succ_of_le (hle x hx))⟩)
      (fun x _ hx => by rw [Finsupp.notMem_support_iff.1 hx, zero_smul]),
      Finset.sum_product, Fin.sum_univ_two, hsum, hsum]
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one]
    ring
  have h := (isWeightedHomogeneous_C (fun v : RelationTerm (fun _ : κ ⊕ κ => m + 1) => ω v.1.1 * exists_monic_division_degree_bound p v)
    (((WittVector.wittMul p j).coeff d : ℤ) : K)).mul
      (IsWeightedHomogeneous.prod d.support (fun x => Function.uncurry
        ![(exists_universal_support_polynomial p (fun _ : κ ⊕ κ => m + 1) K (.inl i)).coeff,
          (exists_universal_support_polynomial p (fun _ : κ ⊕ κ => m + 1) K (.inr i)).coeff] x ^ d x)
        (fun x => d x • (ω (![Sum.inl i, Sum.inr i] x.1) * ((p : ℝ) ^ x.2 / (p : ℝ) ^ m)))
        fun x hx => by
        obtain ⟨b, t⟩ := x
        rw [hf b t ((hle _ hx).trans_lt hj)]
        have := (isWeightedHomogeneous_X K (fun v : RelationTerm (fun _ : κ ⊕ κ => m + 1) =>
          ω v.1.1 * exists_monic_division_degree_bound p v) ⟨(![Sum.inl i, Sum.inr i] b, t), (hle _ hx).trans_lt hj⟩).pow (d (b, t))
        convert this using 2
        · rfl
        · exact congrArg (HMul.hMul _) (variable_weight_eq_pow_ratio (p := p) (⟨(![Sum.inl i, Sum.inr i] b, t),
            (hle _ hx).trans_lt hj⟩ : RelationTerm fun _ : κ ⊕ κ => m + 1)).symm)
  rw [zero_add, key, map_intCast] at h
  rwa [eq_intCast]

private theorem monomial_pair_weight_bound (ω : κ ⊕ κ → ℝ)
    (a : Mat_100 fun _ : κ => m + 1) :
    IsWeightedHomogeneous (fun v : RelationTerm (fun _ : κ ⊕ κ => m + 1) => ω v.1.1 * exists_monic_division_degree_bound p v)
      (ev K _ (universal_pair_lift p K m κ) (monomial a 1))
      (finrank_adjoin_le_card_of_galois_labels p (fun i => ω (.inl i) + ω (.inr i)) a) := by
  rw [monomial_eq, C_1, one_mul, Finsupp.prod, map_prod]
  simp only [map_pow, ev_variable]
  convert IsWeightedHomogeneous.prod a.support _ _ fun v _ =>
    (witt_product_coefficient_weight (K := K) ω v.1.1 v.2).pow (a v) using 1
  simp only [finrank_adjoin_le_card_of_galois_labels, Finsupp.weight_apply, Finsupp.sum, variable_weight_eq_pow_ratio]

private theorem witt_power_product_filtration {b : WittCoordinateLift p κ (Pol_101 K fun _ : tower_index ι φ s => m + 1)}
    {r : WittCoordinateLift p (homogeneous_extension_parameter_space κ φ s) (Pol_101 K fun _ : tower_index ι φ s => m + 1)} {e : κ → ℕ} {c : ℕ}
    (he : ∀ i, e i ≤ c)
    (hb : ∀ i, ∀ j < m + 1, (b i).coeff j ∈ weighted_polynomial_atlas_submodule p K (m + 1) k τ (m * p ^ j) ⊓
      restrictSupport K {a : Mat_100 (fun _ : tower_index ι φ s => m + 1) |
        ∀ v, a v ≠ 0 → v.1.1 = distinguished_tower_index ∧ 0 < v.1.2})
    (hr : ∀ i, ∀ j < m + 1, (r (.inl i)).coeff j ∈ tower_polynomial_subspace p K (m + 1) k τ (e i * p ^ j))
    (a : Mat_100 fun _ : κ ⊕ κ => m + 1) :
    ∃ (N : ℕ) (β : Pol_101 K fun _ : tower_index ι φ s => m + 1)
      (a' : Mat_100 fun _ : homogeneous_extension_parameter_space κ φ s => m + 1),
      ev K _ (Sum.elim b fun i =>
          WittVector.map (atlas_endomorphism K (m + 1) m.succ_pos).toRingHom (r (.inl i)))
          (monomial a 1) =
        atlas_endomorphism K (m + 1) m.succ_pos (ev K _ r (monomial a' 1)) * β ∧
      ev K _ r (monomial a' 1) ∈ tower_polynomial_subspace p K (m + 1) k τ N ∧
      finrank_adjoin_le_card_of_galois_labels p 1 a' = finrank_adjoin_le_card_of_galois_labels p (homogeneous_weight κ) a ∧ (N : ℝ) ≤ c * finrank_adjoin_le_card_of_galois_labels p 1 a * (p : ℝ) ^ m ∧
      β ∈ weight_filtration_1 p _ K (prime_family_weight (m + 1) k τ) (m * finrank_adjoin_le_card_of_galois_labels p 1 a) ∧
      β ∈ weight_filtration_1 p _ K 1 (m * finrank_adjoin_le_card_of_galois_labels p 1 a) := by
  have hp : (0 : ℝ) < (p : ℝ) ^ m := pow_pos (Nat.cast_pos.2 (Fact.out : p.Prime).pos) m
  have one : ∀ (ω : tower_index ι φ s → ℝ) {x : ℝ}, 0 ≤ x →
      (1 : Pol_101 K fun _ : tower_index ι φ s => m + 1) ∈ weight_filtration_1 p _ K ω x := fun ω x hx => by
    have h := pow_mem_weight_filtration_4 (Q := (0 : Pol_101 K fun _ : tower_index ι φ s => m + 1)) (γ := x) (p := p)
      (ω := ω) (Submodule.zero_mem _) 0
    rw [pow_zero, Nat.cast_zero, zero_mul] at h
    exact mem_weight_filtration_mono_2 hx h
  have one' : ev K (fun _ : homogeneous_extension_parameter_space κ φ s => m + 1) r (monomial 0 1) ∈
      tower_polynomial_subspace p K (m + 1) k τ 0 := fun x hx => by
    classical
    rw [monomial_zero', C_1, map_one] at hx
    rw [Finset.mem_singleton.1 (support_monomial_subset (s := 0) (a := (1 : K)) hx)]
    exact map_zero (Finsupp.weight _)
  have hm : a ∈ AddSubmonoid.closure
      (Set.range fun v => (Finsupp.single v 1 : Mat_100 fun _ : κ ⊕ κ => m + 1)) := by
    induction a using Finsupp.induction_linear with
    | zero => exact zero_mem _
    | add a b ha hb => exact add_mem ha hb
    | single v c =>
      rw [← mul_one c, ← smul_eq_mul, ← Finsupp.smul_single]
      exact nsmul_mem (AddSubmonoid.subset_closure (Set.mem_range_self v)) c
  induction hm using AddSubmonoid.closure_induction with
  | zero => exact ⟨0, 1, 0, by simp, one', by simp [finrank_adjoin_le_card_of_galois_labels], by simp [finrank_adjoin_le_card_of_galois_labels], one _ (by simp [finrank_adjoin_le_card_of_galois_labels]),
      one _ (by simp [finrank_adjoin_le_card_of_galois_labels])⟩
  | add x y _ _ hx hy =>
    obtain ⟨N, β, a', e1, e2, spe_100, finite_prime_condition_of_max_valuation_diff, integral_polynomial_hypothesis_of_aux_conditions, eval_zero_combination_eq_sq⟩ := hx
    obtain ⟨N', β', a'', f1, f2, map_ring_bifiltration_exp_mul_exp, lie_bracket_matrix_intertwine, bracket_eq_zero_of_fixed, bracket_map_of_fixed_vector⟩ := hy
    have sp : ∀ {σ : Type} (u v : σ →₀ ℕ),
        (monomial (u + v) 1 : MvPolynomial σ K) = monomial u 1 * monomial v 1 :=
      fun u v => by rw [monomial_mul_monomial, one_mul]
    refine ⟨N + N', β * β', a' + a'', ?_, ?_, ?_, ?_, ?_, ?_⟩
    · rw [sp, sp, map_mul, map_mul, map_mul, e1, f1]
      ring
    · rw [sp, map_mul]
      intro z hz
      obtain ⟨u, hu, v, wed_100, rfl⟩ := exists_add_of_mem_mul_support hz
      exact (map_add _ u v).trans (congrArg₂ (· + ·) (e2 hu) (f2 wed_100))
    · rw [support_partial_degree_add, support_partial_degree_add, spe_100, map_ring_bifiltration_exp_mul_exp]
    · rw [support_partial_degree_add, Nat.cast_add]
      linarith
    · rw [support_partial_degree_add, mul_add]
      exact mul_mem_weight_filtration_add_2 integral_polynomial_hypothesis_of_aux_conditions bracket_eq_zero_of_fixed
    · rw [support_partial_degree_add, mul_add]
      exact mul_mem_weight_filtration_add_2 eval_zero_combination_eq_sq bracket_map_of_fixed_vector
  | mem x hx =>
    obtain ⟨v, rfl⟩ := hx
    have hd := scaled_weight_mul_pow (p := p) v
    have h0 := (monic_division_degree_bound_pos (p := p) v).le
    simp only [MultivariatePolynomials_1.weight_single_1 v, Nat.cast_one, one_mul, Pi.one_apply]
    rw [show (monomial (Finsupp.single v 1) 1 : Pol_101 K fun _ : κ ⊕ κ => m + 1) = X v from rfl, ev_variable]
    generalize wed_100 : exists_monic_division_degree_bound p v = d at hd h0
    obtain ⟨⟨i | i, j⟩, hj⟩ := v
    · have h1 := mem_prime_filtration_iff.1 (hb i j hj).1
      rw [Nat.cast_mul, Nat.cast_pow, ← hd, ← mul_assoc, mul_div_cancel_right₀ _ hp.ne'] at h1
      refine ⟨0, (b i).coeff j, 0, by simp, one', by simp [finrank_adjoin_le_card_of_galois_labels, homogeneous_weight],
        by rw [Nat.cast_zero]; positivity, h1,
        mem_iff_support_weight_le.2 fun z hz => le_trans (le_of_eq ?_) (mem_iff_support_weight_le.1 h1 z hz)⟩
      simp only [finrank_adjoin_le_card_of_galois_labels, Finsupp.weight_apply, Finsupp.sum]
      refine Finset.sum_congr rfl fun w hw => ?_
      rw [((hb i j hj).2 hz w (Finsupp.mem_support_iff.1 hw)).1]
      rfl
    · obtain ⟨w, hw⟩ : ∃ w : RelationTerm fun _ : homogeneous_extension_parameter_space κ φ s => m + 1, w.1 = (.inl i, j) :=
        ⟨⟨(.inl i, j), hj⟩, rfl⟩
      have weighted_idempotent_presentation : ev K (fun _ : homogeneous_extension_parameter_space κ φ s => m + 1) r (monomial (Finsupp.single w 1) 1) =
          (r (.inl i)).coeff j := by
        rw [show (monomial (Finsupp.single w 1) 1 : Pol_101 K fun _ : homogeneous_extension_parameter_space κ φ s => m + 1) =
          X w from rfl, ev_variable, hw]
      refine ⟨e i * p ^ j, 1, Finsupp.single w 1, by rw [weighted_idempotent_presentation, mul_one]; rfl, weighted_idempotent_presentation ▸ hr i j hj, ?_, ?_,
        one _ (by positivity), one _ (by positivity)⟩
      · rw [MultivariatePolynomials_1.weight_single_1, ← wed_100]
        simp [homogeneous_weight, exists_monic_division_degree_bound, hw]
      · rw [mul_assoc, hd, Nat.cast_mul, Nat.cast_pow]
        exact mul_le_mul_of_nonneg_right (Nat.cast_le.2 (he i)) (by positivity)

end

theorem atlas_of_padic_transform (hn : 0 < n) (hnk : n ≤ k) {τ : ι → ℝ} (ρ : κ → MvPolynomial ι ℤ)
    (u : ℕ → φ → MvPolynomial ι ℤ) (p : ℕ) [Fact p.Prime] (hτ : ∀ l, 0 ≤ τ l ∧ τ l ≤ 1 / 4)
    (hρ : ∀ i, (ρ i).totalDegree ≤ k) {c : Pol_101 (PrimeLocalAnalysis.padic_matrix_set_transform p) fun _ : ι => n}
    (hc : c ∈ w_arith.associated_submodule_2 p (PrimeLocalAnalysis.padic_matrix_set_transform p) n k (indexed_padic_subspace p n ρ)) {A : Pol_101
      (PrimeLocalAnalysis.padic_matrix_set_transform p) fun _ : ι => n}
    (hA : A ∈ weight_filtration_1 p _ (PrimeLocalAnalysis.padic_matrix_set_transform p) 1 k) :
    specialize_option_vars (s := s) (φ := φ) p (PrimeLocalAnalysis.padic_matrix_set_transform p) n k τ (c * A) ∈
        weight_filtration_1 p _ (PrimeLocalAnalysis.padic_matrix_set_transform p) (prime_family_weight n k τ) (atlas_endomorphism_degree_bound n k) ∧
      tower_atlas p (PrimeLocalAnalysis.padic_matrix_set_transform p) n k hn τ (atlas_endomorphism_degree_bound n k)
          (specialize_option_vars (s := s) p (PrimeLocalAnalysis.padic_matrix_set_transform p) n k τ (c * A)) ∈
        w_arith.associated_submodule_2 p (PrimeLocalAnalysis.padic_matrix_set_transform p) n (polynomial_degree_bound_12 k) (tower_witt_lift (s := s) p n k τ ρ u) *
          weight_filtration_1 p _ (PrimeLocalAnalysis.padic_matrix_set_transform p) 1 (2 * (atlas_endomorphism_degree_bound n k : ℝ)) := by
  classical
  obtain ⟨B, hB, rfl⟩ := hc
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
  have hk : 1 ≤ k := by omega
  have hp : (0 : ℝ) < (p : ℝ) ^ m := pow_pos (Nat.cast_pos.2 (Fact.out : p.Prime).pos) m
  have hκ := fun l => coordinate_degree_le (m + 1) k τ l (hτ l).2
  have h_mem_2343 : A ∈ weight_filtration_1 p _ _ (fun l => (weighted_coordinate_degree (m + 1) k τ l : ℝ))
      (((m + 1 + 1) * k ^ 2 : ℕ) * k) := mem_iff_support_weight_le.2 fun a ha =>
    (adjoint_bound_mono (fun l => Nat.cast_le.2 (hκ l)) a).trans <| by
      rw [constant_label_weight]
      exact mul_le_mul_of_nonneg_left (mem_iff_support_weight_le.1 hA a ha) (Nat.cast_nonneg _)
  obtain ⟨dA, h_loc_7880⟩ := specialize_option_vars_filtration (s := s) (φ := φ) k τ (hn := hn) (hd := hA) (he := h_mem_2343)
  have fac := witt_power_product_filtration (r := tower_witt_lift (s := s) p (m + 1) k τ ρ u)
    (b := fun i => tower_witt_polynomial p _ (m + 1) (weighted_degree_2 (weighted_coordinate_degree (m + 1) k τ) (ρ i)))
    (c := k * ((m + 1 + 1) * k ^ 2))
    (fun i => (weighted_degree_le_mul _ (ρ i) _ hκ).trans (Nat.mul_le_mul_right _ (hρ i)))
    (fun i j hj => level_indices_of_lt _ (m + 1) k τ _ hj)
    (fun i j hj => witt_coordinate_of_lt (m + 1) k τ ρ u i hj)
  have log_terms_le_fractional_powers : k * ((m + 1 + 1) * k ^ 2) * (2 * k) + (m + 1 + 1) * k ^ 2 * k + 3 * ((m + 1) * k) ≤
      atlas_endomorphism_degree_bound (m + 1) k := by
    have exists_uniform_valuation_bound_of_is_algebraic : ∀ a ≤ 5, (m + 2) * k ^ a ≤ (m + 2) * k ^ 5 := fun a ha =>
      Nat.mul_le_mul_left _ (Nat.pow_le_pow_right hk ha)
    have h2 := exists_uniform_valuation_bound_of_is_algebraic 4 (by norm_num)
    have h3 := exists_uniform_valuation_bound_of_is_algebraic 3 (by norm_num)
    have h4 := exists_uniform_valuation_bound_of_is_algebraic 1 (by norm_num)
    rw [atlas_endomorphism_degree_bound, monomial_count_1]
    nlinarith
  have exi_138 : k ≤ polynomial_degree_bound_12 k := by
    have := Nat.le_self_pow (show 8 ≠ 0 by norm_num) k
    rw [polynomial_degree_bound_12]
    omega
  have h_loc_14997 := fun i j (hj : j < m + 1) =>
    specialize_witt_coordinate (s := s) (φ := φ) (p := p) k τ ρ i hj
  have h_loc_2199 := fun i j (hj : j < m + 1) =>
    truncated_coordinate_formula (s := s) (p := p) k τ ρ hn u i hj
  generalize specialize_option_vars (s := s) (φ := φ) p (PrimeLocalAnalysis.padic_matrix_set_transform p) (m + 1) k τ = Φ at dA h_loc_7880 h_loc_14997 ⊢
  generalize hz : (Sum.elim (fun i => tower_witt_polynomial (ι := ι) (φ := φ) (s := s) p
    (PrimeLocalAnalysis.padic_matrix_set_transform p) (m + 1) (weighted_degree_2 (weighted_coordinate_degree (m + 1) k τ) (ρ i))) fun i =>
      WittVector.map (atlas_endomorphism (PrimeLocalAnalysis.padic_matrix_set_transform p) (m + 1) m.succ_pos).toRingHom
        (tower_witt_lift (s := s) p (m + 1) k τ ρ u (.inl i))) = z at fac
  have e : Φ.comp (ev (PrimeLocalAnalysis.padic_matrix_set_transform p) (fun _ : κ => m + 1) (indexed_padic_subspace p (m + 1) ρ)) =
      (ev (PrimeLocalAnalysis.padic_matrix_set_transform p) _ z).comp (ev _ _ (universal_pair_lift p (PrimeLocalAnalysis.padic_matrix_set_transform p) m κ)) := by
    refine AlgHom.ext fun Q => ?_
    rw [AlgHom.comp_apply, AlgHom.comp_apply, map_coordinate_eval, map_coordinate_eval]
    refine DFunLike.congr_fun (ev_eq_of_truncate_eq fun i => ?_) Q
    have t := fun y => truncate_eval_universal_witt (K := PrimeLocalAnalysis.padic_matrix_set_transform p) (dep := fun _ : κ ⊕ κ => m + 1) z y
    have t1 := MultivariatePolynomial_2.truncate_eq_iff_coeff_eq.2 fun j hj => h_loc_14997 i j (Nat.lt_succ_of_le hj)
    have t2 : WittVector.truncate (m + 1) (z (.inr i)) = WittVector.truncate (m + 1)
        (aeval (tower_witt_coordinate_lift p (PrimeLocalAnalysis.padic_matrix_set_transform p) (m + 1)) (exists_homogeneous_extension (s := s)
          (weighted_coordinate_degree (m + 1) k τ) (weighted_degree_2 (weighted_coordinate_degree (m + 1) k τ) (ρ i)) (ρ i))) :=
      MultivariatePolynomial_2.truncate_eq_iff_coeff_eq.2 fun j hj => by rw [← hz]; exact h_loc_2199 i j (Nat.lt_succ_of_le hj)
    refine t1.trans ?_
    simp only [WittCoordinateLift.map, universal_pair_lift] at t ⊢
    rw [map_mul, map_mul, map_mul, t, t, t2, ← hz]
    rfl
  obtain ⟨Z, int_109⟩ : ∃ Z : Submodule (PrimeLocalAnalysis.padic_matrix_set_transform p) (Pol_101 (PrimeLocalAnalysis.padic_matrix_set_transform p)
      fun _ : tower_index ι φ s => m + 1), ∀ X, X ∈ Z ↔
      X * Φ A ∈ weight_filtration_1 p _ _ (prime_family_weight (m + 1) k τ) (atlas_endomorphism_degree_bound (m + 1) k) ∧
        tower_atlas p _ (m + 1) k hn τ (atlas_endomorphism_degree_bound (m + 1) k) (X * Φ A) ∈
          w_arith.associated_submodule_2 p _ (m + 1) (polynomial_degree_bound_12 k) (tower_witt_lift (s := s) p (m + 1) k τ ρ u) *
            weight_filtration_1 p _ _ 1 (2 * (atlas_endomorphism_degree_bound (m + 1) k : ℝ)) :=
    ⟨(weight_filtration_1 p _ _ (prime_family_weight (m + 1) k τ) (atlas_endomorphism_degree_bound (m + 1) k) ⊓
      (w_arith.associated_submodule_2 p _ (m + 1) (polynomial_degree_bound_12 k) (tower_witt_lift (s := s) p (m + 1) k τ ρ u) *
        weight_filtration_1 p _ _ 1 (2 * (atlas_endomorphism_degree_bound (m + 1) k : ℝ))).comap
      ({ toFun := tower_atlas p _ (m + 1) k hn τ (atlas_endomorphism_degree_bound (m + 1) k)
         map_add' := weighted_transform_add _
         map_smul' := weighted_transform_smul _ } : _ →ₗ[PrimeLocalAnalysis.padic_matrix_set_transform p] _)).comap
        (LinearMap.mulRight _ (Φ A)),
      fun _ => Iff.rfl⟩
  rw [AlgHom.toLinearMap_apply, map_mul, ← int_109, ← AlgHom.comp_apply, e]
  refine map_mem_of_support_monomials_mem _ fun a ha => ?_
  rw [AlgHom.comp_apply]
  refine map_mem_of_support_monomials_mem _ fun b hb => ?_
  have lo : finrank_adjoin_le_card_of_galois_labels p (homogeneous_weight κ) b = finrank_adjoin_le_card_of_galois_labels p 1 a :=
    (monomial_pair_weight_bound _ a (mem_support_iff.1 hb)).trans
      (by simp [homogeneous_weight, constant_label_weight])
  have hi : finrank_adjoin_le_card_of_galois_labels p 1 b = 2 * finrank_adjoin_le_card_of_galois_labels p 1 a :=
    (monomial_pair_weight_bound 1 a (mem_support_iff.1 hb)).trans
      (by rw [← constant_label_weight]; norm_num)
  have harnack_imaginary_part := mem_filtration_iff_support.1 hB.1 a ha
  have hak := mem_iff_support_weight_le.1 hB.2 a ha
  obtain ⟨N, β, a', e1, e2, spe_100, finite_prime_condition_of_max_valuation_diff, integral_polynomial_hypothesis_of_aux_conditions, eval_zero_combination_eq_sq⟩ := fac b
  have m0 : (0 : ℝ) ≤ m := Nat.cast_nonneg _
  have n1 : (N : ℝ) / (p : ℝ) ^ m ≤ (k * ((m + 1 + 1) * k ^ 2) : ℕ) * (2 * (k : ℝ)) := by
    rw [div_le_iff₀ hp]
    refine finite_prime_condition_of_max_valuation_diff.trans (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left ?_ (Nat.cast_nonneg _))
      hp.le)
    linarith
  have n0 : 0 ≤ (N : ℝ) / (p : ℝ) ^ m := by positivity
  have power_growth_estimate_of_le_pow : (m : ℝ) * finrank_adjoin_le_card_of_galois_labels p 1 b ≤ m * (2 * k) := mul_le_mul_of_nonneg_left (by linarith) m0
  have galois_measure_condition_3 := (Nat.cast_le (α := ℝ)).2 log_terms_le_fractional_powers
  have bracket_quadratic_form_le : (0 : ℝ) ≤ (m + 1 + 1) * k ^ 2 * k := by positivity
  have definable_formula_exists_arrays : (0 : ℝ) ≤ (m + 1) * k := by positivity
  push_cast at n1 galois_measure_condition_3 dA h_loc_7880
  obtain ⟨N', hN'⟩ : ∃ N', p ^ m * atlas_endomorphism_degree_bound (m + 1) k = N + N' :=
    Nat.exists_eq_add_of_le (by
      have : (N : ℝ) ≤ atlas_endomorphism_degree_bound (m + 1) k * (p : ℝ) ^ m := (div_le_iff₀ hp).1 (by linarith)
      rw [mul_comm]
      exact_mod_cast this)
  have polynomial_bound_by_sixth_power : (N' : ℝ) / (p : ℝ) ^ m = atlas_endomorphism_degree_bound (m + 1) k - N / (p : ℝ) ^ m := by
    rw [eq_sub_iff_add_eq, ← add_div, div_eq_iff hp.ne', add_comm, mul_comm]
    exact_mod_cast hN'.symm
  have tez_100 := lift_mem_weighted_submodule e2
  have twm_100 : β * Φ A ∈ weight_filtration_1 p _ _ (prime_family_weight (m + 1) k τ) (N' / (p : ℝ) ^ m) :=
    mem_weight_filtration_mono_2 (by linarith) (mul_mem_weight_filtration_add_2 integral_polynomial_hypothesis_of_aux_conditions dA)
  rw [int_109, e1, mul_assoc]
  refine ⟨mem_weight_filtration_mono_2 (by linarith) (mul_mem_weight_filtration_add_2 (mem_prime_filtration_iff.1 tez_100) twm_100), ?_⟩
  rw [tower_atlas, Nat.add_sub_cancel, hN', weighted_transform_mul tez_100 (mem_prime_filtration_iff.2 twm_100),
    weighted_transform_atlas_endomorphism e2]
  refine Submodule.mul_mem_mul ⟨monomial a' 1, ⟨mem_filtration_iff_support.2 fun x hx => ?_, mem_iff_support_weight_le.2 fun x hx => ?_⟩,
    rfl⟩ (mem_weight_filtration_mono_2 ?_ (weighted_transform_mem_filtration_1 (mul_mem_weight_filtration_add_2 eval_zero_combination_eq_sq h_loc_7880)))
  · rwa [Finset.mem_singleton.1 (support_monomial_subset hx), spe_100, lo]
  · rw [Finset.mem_singleton.1 (support_monomial_subset hx), spe_100, lo]
    exact hak.trans (by exact_mod_cast exi_138)
  · rw [Nat.add_sub_cancel]
    linarith

end ExplicitBounds_1.polynomial_lifting_property
