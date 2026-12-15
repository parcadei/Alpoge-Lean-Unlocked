module
public import P.ReductionOfCanonicalHeightHypotheses_M59532

@[expose] public section

namespace Ari_102.PolynomialEliminationData.dedekind_bound_1
open Finset FiniteCombinatorics_1 Classical
open FiniteModularCombinatorics (modular_matrix_space)
open W (F)
open Fintype (card)
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
noncomputable section

namespace FiniteFamilies_5

section bounded_labels_of_atlas
variable {z : ℕ} [hz : Fact (2 ≤ z)] {Γ : BlockMatrixModel (Fin z) z} {R N ι H G Λ : Type} [Fintype ι] [Fintype H] [Fintype G]
  {c c' L β ld : ℕ} {𝓦 : EtaleSubstitutionSystem}

lemma fin_orthonormal_basis_weighted_sum {ν : (R → F) → N} (h : fin_orthonormal_basis Γ c ν) (r : ι → R) (f : ι → N → F → ℕ) (hι : WeightedIrreducibilityBounds z c' ι)
    (hf : ∀ j n t, f j n t ≤ L) : fin_orthonormal_basis Γ (2 * c + 2 * (c' + L) + 410) fun ω => ∑ j, f j (ν ω) (ω (r j)) := by
  have determinant_product_equations_of_fintype := hz.out
  have coordinate_height_bound_one : 1 ≤ z := by omega
  have hm : card ι * L ≤ z ^ (c' + L) := by
    rw [pow_add]; exact Nat.mul_le_mul hι (le_pow_self L)
  have hι' : WeightedIrreducibilityBounds z (c' + L) ι := hι.trans (Nat.pow_le_pow_right coordinate_height_bound_one (by omega))
  have := h.sum' (fun j => some (r j)) f hι' le_rfl (m := z ^ (c' + L)) (fun n b => (Finset.sum_le_card_nsmul _ _ _
    fun j _ => hf j n (b j)).trans (by simpa using hm)) (by positivity)
  refine this.mono ?_ le_rfl
  calc 2 * z ^ (c' + L) ≤ z * z ^ (c' + L) := Nat.mul_le_mul_right _ determinant_product_equations_of_fintype
    _ = z ^ (c' + L + 1) := by ring
    _ ≤ _ := Nat.pow_le_pow_right coordinate_height_bound_one (by omega)

lemma weighted_irreducibility_uniform_bounds : WeightedIrreducibilityBounds z (card H + 4) (UniformBounds_1 z H) := by
  have determinant_product_equations_of_fintype := hz.out
  have h1 : card H ≤ z ^ card H := (Nat.lt_pow_self (by omega)).le
  show card (UniformBounds_1 z H) ≤ _
  simp only [UniformBounds_1, Fintype.card_prod, Fintype.card_sum, Fintype.card_fin, Fintype.card_bool, Fintype.card_unit]
  calc z * card H * (2 + 1) ≤ z * z ^ card H * (z * z) := by gcongr; nlinarith
    _ ≤ z ^ (card H + 4) := by
      rw [show card H + 4 = 1 + card H + 2 + 1 by ring, pow_add, pow_add, pow_add, pow_one, pow_two]
      exact Nat.le_mul_of_pos_right _ (by omega)

lemma support_complexity_bound_le (h β ld : ℕ) (s : finite_support_data) : support_complexity_bound h β ld s ≤ ld + 1 + 2 * β * h := by
  cases s <;> simp [support_complexity_bound]

private lemma weighted_bounds_product_fin : WeightedIrreducibilityBounds z (2 * card H + card (H × G) + 10) ((H × G) × Fin z) := by
  have determinant_product_equations_of_fintype := hz.out
  show card ((H × G) × Fin z) ≤ _
  rw [Fintype.card_prod (H × G), Fintype.card_fin]
  calc card (H × G) * z ≤ z ^ card (H × G) * z := by gcongr; exact (Nat.lt_pow_self (by omega)).le
    _ = z ^ (card (H × G) + 1) := by ring
    _ ≤ _ := Nat.pow_le_pow_right (by omega) (by omega)

private lemma weighted_bounds_sum_option : WeightedIrreducibilityBounds z (2 * card H + card (H × G) + 10) (UniformBounds_1 z H ⊕ Option (Fin z × H)) := by
  have determinant_product_equations_of_fintype := hz.out
  have hX : card (UniformBounds_1 z H) ≤ z ^ (card H + 4) := weighted_irreducibility_uniform_bounds
  have hY : card (Fin z × H) ≤ card (UniformBounds_1 z H) := by
    simp only [UniformBounds_1, Fintype.card_prod, Fintype.card_sum, Fintype.card_bool, Fintype.card_unit]; omega
  have h1 : 1 ≤ z ^ (card H + 4) := Nat.one_le_pow _ _ (by omega)
  show card (UniformBounds_1 z H ⊕ Option (Fin z × H)) ≤ _
  rw [Fintype.card_sum, Fintype.card_option]
  calc card (UniformBounds_1 z H) + (card (Fin z × H) + 1) ≤ z ^ 2 * z ^ (card H + 4) := by
        nlinarith [Nat.pow_le_pow_left determinant_product_equations_of_fintype 2]
    _ = z ^ (card H + 6) := by ring
    _ ≤ _ := Nat.pow_le_pow_right (by omega) (by omega)

variable {r : (R → F) → ℕ} (hr : fin_orthonormal_basis Γ c r) (evaluate_at : UniformBounds_1 z H → R)
include hr

lemma fin_orthonormal_basis_sum_uniform_bound : fin_orthonormal_basis Γ (2 * c + 2 * (card H + 4 + (ld + 1 + 2 * β * card H)) + 410)
    fun ω => ∑ i, uniform_index_bound β ld (r ω) (fun i => ω (evaluate_at i)) i := by
  refine fin_orthonormal_basis_weighted_sum hr evaluate_at (fun i n t => if i.1.1 < n ∧ t = 1 then support_complexity_bound (card H) β ld (three_term_support i.2) else 0) weighted_irreducibility_uniform_bounds
    fun i n t => ?_
  split_ifs
  exacts [support_complexity_bound_le .., Nat.zero_le _]

lemma exceptional_integer_coordinate_bound (i : UniformBounds_1 z H) : fin_orthonormal_basis Γ (2 * c + 2 * (card H + 4 + (ld + 1 + 2 * β * card H)) + 410)
    fun ω => exists_common_exceptional_integer (uniform_index_bound β ld (r ω) fun i => ω (evaluate_at i)) i := by
  refine fin_orthonormal_basis_weighted_sum hr evaluate_at (fun j n t => if Fintype.equivFin _ j < Fintype.equivFin _ i then
    if j.1.1 < n ∧ t = 1 then support_complexity_bound (card H) β ld (three_term_support j.2) else 0 else 0) weighted_irreducibility_uniform_bounds fun j n t => ?_
  split_ifs
  exacts [support_complexity_bound_le .., Nat.zero_le _, Nat.zero_le _]


lemma arithmetic_reduction_coordinate_bound (i : Option (Fin z × H)) : fin_orthonormal_basis Γ (2 * c + 2 * card H + 2000) fun ω => reduction_of_canonical_height_hypotheses (r ω) (fun i => ω (evaluate_at i)) i := by
  cases i with
  | none =>
    have := (hr.lie_102 evaluate_at (fun j n t => ¬ j.1.1 < n ∧ t = 1) weighted_irreducibility_uniform_bounds).map (· ≠ 0)
    refine (this.mono ?_).congr fun ω => ?_
    · omega
    · simp only [reduction_of_canonical_height_hypotheses]; congr 2; ext; simp
  | some j =>
    exact ((hr.exi_114 (fin_orthonormal_basis.wei_100 fun t : Bool ⊕ Unit => fin_orthonormal_basis.relative_differential_annulus_bound (Γ := Γ) (evaluate_at (j, t)))).map
      fun p => j.1 < p.1 ∧ ¬ ternary_coordinate_condition p.2).mono (by simp; omega)

lemma permuted_family_coordinate_bound (fl : G → Equiv.Perm H) (A : H → finite_family_index_3 𝓦.W H G β ld) (eventually_one_le_weighted_norm_sq : H → Fin z × H → Bool × Fin β → Λ)
    (v : H) (i : UniformBounds_1 z H ⊕ Option (Fin z × H)) : fin_orthonormal_basis Γ (3 * c + 2 * (card H + (ld + 1 + 2 * β * card H)) + 2000)
    fun ω => coordinate_height_data fl A eventually_one_le_weighted_norm_sq (r ω) (fun i => ω (evaluate_at i)) v i := by
  cases i with
  | inl i =>
    exact ((hr.exi_114 ((fin_orthonormal_basis.relative_differential_annulus_bound (Γ := Γ) (evaluate_at i)).exi_114 (exceptional_integer_coordinate_bound hr evaluate_at (β := β) (ld := ld) i))).map fun p =>
      differential_height_of_vector (divided_difference_bound fl) (fun v w => A i.1.2 (three_term_support i.2) v fun l => w (l.map (eventually_one_le_weighted_norm_sq v i.1) id))
        (i.1.1 < p.1 ∧ p.2.1 = 1) p.2.2 v).mono (by omega)
  | inr i =>
    have := (arithmetic_reduction_coordinate_bound hr evaluate_at i).map fun p (_ : Λ ⊕ (H × G) × Fin z → 𝓦.W) => (algebraic_independent_of_adjoin_eq_top (¬ p) : DifferentialHeightData)
    exact this.mono (by omega)
end bounded_labels_of_atlas

section filtration_pair_component
variable {R U X' H : Type} [Fintype R] [Fintype U] [Fintype X'] [Fintype H] {scaled_pair_sum : R → Option (ℕ × Bool)}
  {σ i z : ℕ}

abbrev extend_optional_index (scaled_pair_sum : R → Option (ℕ × Bool)) (U : Type) (i : ℕ) : R ⊕ U × (Bool ⊕ Unit) → Option (ℕ × Bool) :=
  Sum.elim scaled_pair_sum fun r => r.2.elim (fun c => some (i, c)) fun _ => none

lemma window_bool_fiber_le_sigma {ω} (h : Num_100 σ (extend_optional_index scaled_pair_sum U i) ω) (c : Bool) : o097893 (fun u : U => ω (.inr (u, .inl c)) = 1) ≤ σ := by
  refine le_trans ?_ (h (i, c))
  refine Finset.card_le_card_of_injOn (fun u => .inr (u, .inl c)) (fun u hu => ?_) fun u _ v _ e => ?_
  · simp only [Finset.coe_filter, Set.mem_ofPred_eq, Finset.mem_univ, true_and] at hu ⊢
    exact ⟨by simp [extend_optional_index], hu⟩
  · simpa using e

lemma sum_lattice_heights_le_twice_sigma {ω} (h : Num_100 σ (extend_optional_index scaled_pair_sum (X' × Fin z × H) i) ω) (r : X' → ℕ) :
    ∑ o, lattice_height_data_1 (r o) (fun i : UniformBounds_1 z H => ω (.inr ((o, i.1), i.2))) ≤ 2 * σ := by
  calc ∑ o, lattice_height_data_1 (r o) (fun i : UniformBounds_1 z H => ω (.inr ((o, i.1), i.2)))
      ≤ ∑ o, ∑ j : Fin z × H, ∑ c : Bool, (if ω (.inr ((o, j), .inl c)) = 1 then 1 else 0) := by
        gcongr with o
        rw [lattice_height_data_1, count_eq_sum_indicator, Fintype.sum_prod_type]
        gcongr with j _ c
        split_ifs <;> simp_all
    _ = ∑ c : Bool, ∑ u : X' × Fin z × H, (if ω (.inr (u, .inl c)) = 1 then 1 else 0) := by
        conv_rhs => rw [Finset.sum_comm, Fintype.sum_prod_type]
    _ ≤ ∑ _c : Bool, σ := by
        gcongr with c
        rw [← count_eq_sum_indicator]
        exact window_bool_fiber_le_sigma h c
    _ = 2 * σ := by simp

lemma sum_sq_window_le {β ld : ℕ} {ω} (h : Num_100 σ (extend_optional_index scaled_pair_sum (X' × Fin z × H) i) ω) (r : X' → ℕ) (hr : ∀ o, r o ≤ z) :
    ∑ o, (∑ j, uniform_index_bound β ld (r o) (fun i : UniformBounds_1 z H => ω (.inr ((o, i.1), i.2))) j) ^ 2 ≤
      2 * ∑ o, (r o * card H * (ld + 1)) ^ 2 + 8 * card H * (2 * β * card H) ^ 2 * (z * σ) := by
  set wed_100 := fun o => lattice_height_data_1 (r o) (fun i : UniformBounds_1 z H => ω (.inr ((o, i.1), i.2)))
  have key : ∀ o, (∑ j, uniform_index_bound β ld (r o) (fun i : UniformBounds_1 z H => ω (.inr ((o, i.1), i.2))) j) ^ 2 ≤
      2 * (r o * card H * (ld + 1)) ^ 2 + 2 * (2 * β * card H) ^ 2 * (2 * z * card H) * wed_100 o := by
    intro o
    have h1 := residue_model_sum_bound (β := β) (ld := ld) (r := r o) fun i : UniformBounds_1 z H => ω (.inr ((o, i.1), i.2))
    have h2 : wed_100 o ≤ 2 * z * card H :=
      (sum_lattice_height_sq_le _).trans (by have := hr o; nlinarith)
    set S := ∑ j, uniform_index_bound β ld (r o) (fun i : UniformBounds_1 z H => ω (.inr ((o, i.1), i.2))) j
    set a := r o * card H * (ld + 1)
    set B := 2 * β * card H
    have h3 : (B * wed_100 o) ^ 2 ≤ B ^ 2 * (2 * z * card H) * wed_100 o := by
      rw [mul_pow, sq (wed_100 o), mul_assoc]; gcongr
    change S ≤ a + B * wed_100 o at h1
    have h4 : (a + B * wed_100 o) ^ 2 ≤ 2 * a ^ 2 + 2 * (B * wed_100 o) ^ 2 := by
      zify; nlinarith [sq_nonneg ((a : ℤ) - B * wed_100 o)]
    nlinarith [Nat.pow_le_pow_left h1 2]
  calc _ ≤ ∑ o, (2 * (r o * card H * (ld + 1)) ^ 2 + 2 * (2 * β * card H) ^ 2 * (2 * z * card H) * wed_100 o) :=
        Finset.sum_le_sum fun o _ => key o
    _ = 2 * ∑ o, (r o * card H * (ld + 1)) ^ 2 + 2 * (2 * β * card H) ^ 2 * (2 * z * card H) * ∑ o, wed_100 o := by
        rw [Finset.sum_add_distrib, Finset.mul_sum, Finset.mul_sum]
    _ ≤ _ := by
        have := sum_lattice_heights_le_twice_sigma h r
        have : 2 * (2 * β * card H) ^ 2 * (2 * z * card H) * ∑ o, wed_100 o ≤
            2 * (2 * β * card H) ^ 2 * (2 * z * card H) * (2 * σ) := by gcongr
        nlinarith
end filtration_pair_component

variable {H G : Type} [Fintype H] [Fintype G] [AddCommGroup H]

def ComputableCoordinatePredicates {W Λ : Type} {z β : ℕ} (eventually_one_le_weighted_norm_sq : H → Fin z × H → Bool × Fin β → Λ) (r : ℕ) (x : H → Λ → W) : Prop :=
  ∀ u : Fin z × H, u.1 < r → ∀ v t, x v (eventually_one_le_weighted_norm_sq v u (true, t)) = x (v + u.2) (eventually_one_le_weighted_norm_sq (v + u.2) u (false, t))

theorem scaled_pair_sum_matrix_bound (fl : G → Equiv.Perm H) (β ld c : ℕ) : ∃ c', c ≤ c' ∧ ∀ (𝒜 : PeriodDomainRepresentation) (X X' R Λ : Type) [Fintype X]
    [Fintype X'] [Fintype R] [Fintype Λ] (ε : X' × H ≃ X) (scaled_pair_sum : R → Option (ℕ × Bool))
    (V : (R → F) → (𝒜.RationalMatrixFamilyBounds → 𝒜.W) → DifferentialHeightData) (q : (R → F) → (X → Λ → 𝒜.W) → Prop) (r : X' → (R → F) → ℕ)
    (eventually_one_le_weighted_norm_sq : H → Fin 𝒜.z × H → Bool × Fin β → Λ) (N N' : ℕ), 𝒜.AffineRelationSystem → 𝒜.k < 𝒜.km →
    finite_permutation_bound 𝒜.𝓕 𝒜.p (𝒜.P.i₀ + 𝒜.k) fl β ld → finite_matrix_family_condition 𝒜.P 𝒜.k 𝒜.f scaled_pair_sum V → (∀ o, fin_orthonormal_basis 𝒜.Γ c (r o)) →
    (∀ o κ, c' * r o κ ≤ 𝒜.z) → card R ≤ 𝒜.nb → card X * 𝒜.Γ.hom_100 c' ≤ 𝒜.nb →
    (∀ κ, Num_100 𝒜.σ₁ scaled_pair_sum κ → ∑ o, (r o κ + 1) ≤ N') →
    RationalBoxApproximation 𝒜 c N (Num_100 𝒜.σ₁ scaled_pair_sum) V (fun κ a => algebraic_independent_of_adjoin_eq_top (q κ a ∧ ∀ o, ComputableCoordinatePredicates eventually_one_le_weighted_norm_sq (r o κ) fun v => a (ε (o, v)))) →
    ∃ (R' Λ' : Type) (_ : Fintype R') (_ : Fintype Λ') (extend_pair_index : R' → Option (ℕ × Bool))
      (V' : (R' → F) → (𝒜.RationalMatrixFamilyBounds → 𝒜.W) → DifferentialHeightData) (ι : R → R') (μ : Λ → Λ') (M : X' → (R' → F) → ℕ)
      (cm : H → (H × G) × Fin 𝒜.z → Λ'), card R' ≤ card R + 3 * card X * 𝒜.z ∧ finite_matrix_family_condition 𝒜.P (𝒜.k + 1) 𝒜.f extend_pair_index V' ∧
      (∀ ω, Num_100 𝒜.σ₁ extend_pair_index ω → Num_100 𝒜.σ₁ scaled_pair_sum fun i => ω (ι i)) ∧ (∀ o, fin_orthonormal_basis 𝒜.Γ c' (M o)) ∧
      (∀ o ω, M o ω ≤ c' * r o fun i => ω (ι i)) ∧
      (∀ ω, Num_100 𝒜.σ₁ extend_pair_index ω → ∑ o, M o ω ^ 2 ≤
        2 * ∑ o, ((r o fun i => ω (ι i)) * card H * (ld + 1)) ^ 2 + c' * (𝒜.z * 𝒜.σ₁)) ∧
      RationalBoxApproximation (𝒜.next 1) c' (N + c' * N') (Num_100 𝒜.σ₁ extend_pair_index) V' fun ω (a : X → Λ' → 𝒜.W) =>
        algebraic_independent_of_adjoin_eq_top (q (fun i => ω (ι i)) (fun x l => a x (μ l)) ∧
          ∀ o, GradedFractionGenerators (action_endpoint fl) (fun _ => M o ω) fun v s => a (ε (o, v)) (cm v s)) := by
  classical
  refine ⟨c + (3 * c + 2 * (card H + 4 + (ld + 1 + 2 * β * card H)) + 2000) + 4 * card H + card (H × G) + 20 +
    card H * (ld + 1 + 4 * β * card H) +
    card H * (card H * card G * (card H * (ld + 1 + 4 * β * card H)) + 4 * card H + 1) +
    8 * card H * (2 * β * card H) ^ 2, by omega, ?_⟩
  intro 𝒜 X X' R Λ _ _ _ _ ε scaled_pair_sum V q r eventually_one_le_weighted_norm_sq N N' h_loc_2816 hk h_mem_2352 h_loc_15886 h_arg_6787 h_ne_zero_640 h1 h2 hN' hst
  have := 𝒜.hz
  have determinant_product_equations_of_fintype := 𝒜.hz.out
  set L := card H * (ld + 1 + 4 * β * card H) with hL
  set n₁ := card H * (card H * card G * L + 4 * card H + 1) with hn₁
  set c₁ := 3 * c + 2 * (card H + 4 + (ld + 1 + 2 * β * card H)) + 2000 with hc₁
  set K := 8 * card H * (2 * β * card H) ^ 2 with hK
  generalize hc' : c + c₁ + 4 * card H + card (H × G) + 20 + L + n₁ + K = c' at h_ne_zero_640 h2 ⊢
  have hX : card X = card X' * card H := by rw [← Fintype.card_prod]; exact (Fintype.card_congr ε).symm
  have bounded_integral_weighted_coeff : 𝒜.z ≤ 𝒜.Γ.hom_100 c' :=
    le_trans (le_trans (by simp) (Nat.pow_le_pow_right (by omega) (by omega : 1 ≤ c'))) pow_le_homogeneous_vanishing_bound
  have hD : 𝒜.𝓕.D = 𝒜.P.DifferentialGeneratingSystem.D := h_loc_2816.1
  choose A hA h_loc_14065 using h_mem_2352
  have hst' : RationalBoxApproximation 𝒜 c N (Num_100 𝒜.σ₁ scaled_pair_sum) V fun κ a => algebraic_independent_of_adjoin_eq_top (q κ a) * ∏ u : X' × Fin 𝒜.z × H,
      algebraic_independent_of_adjoin_eq_top ((u.2.1 : ℕ) < r u.1 κ → ∀ v t, a (ε (u.1, v)) (eventually_one_le_weighted_norm_sq v u.2 (true, t)) =
        a (ε (u.1, v + u.2.2)) (eventually_one_le_weighted_norm_sq (v + u.2.2) u.2 (false, t))) :=
    hst.congr fun κ a => by
      rw [prod_indicator_eq_indicator_forall, indicator_mul_indicator]
      exact indicator_congr ⟨fun h => ⟨h.1, fun o j => h.2 (o, j)⟩, fun h => ⟨h.1, fun u => h.2 u.1 u.2⟩⟩
  have hg : ∀ κ (a : X → Λ → 𝒜.W) (u : X' × Fin 𝒜.z × H),
      IndicatorDecomposition 𝒜.P.DifferentialGeneratingSystem.D (𝒜.P.i₀ + 𝒜.k) 𝒜.p ((u.2.1 : ℕ) < r u.1 κ → ∀ v t, a (ε (u.1, v)) (eventually_one_le_weighted_norm_sq v u.2 (true, t)) =
        a (ε (u.1, v + u.2.2)) (eventually_one_le_weighted_norm_sq (v + u.2.2) u.2 (false, t)))
      (fun s => if (u.2.1 : ℕ) < r u.1 κ then
        finite_support_height_data (𝓦 := 𝒜.period_domain_finite_data) fl (A u.2.2) (fun v t => a (ε (u.1, v)) (eventually_one_le_weighted_norm_sq v u.2 t)) s else algebraic_independent_of_adjoin_eq_top (s = none)) := by
    intro κ a u
    by_cases hact : (u.2.1 : ℕ) < r u.1 κ
    · simp only [hact, ite_true, true_imp_iff]
      rw [← hD]
      exact hA u.2.2 fun v t => a (ε (u.1, v)) (eventually_one_le_weighted_norm_sq v u.2 t)
    · simp only [hact, ite_false, false_imp_iff]
      exact IndicatorDecomposition.prime_measure_scale_estimate _
  have h3 : card (X' × Fin 𝒜.z × H) ≤ 𝒜.nb := by
    refine le_trans ?_ h2
    rw [hX, Fintype.card_prod, Fintype.card_prod, Fintype.card_fin]
    calc card X' * (𝒜.z * card H) = card X' * card H * 𝒜.z := by ring
      _ ≤ _ := Nat.mul_le_mul_left _ bounded_integral_weighted_coeff
  obtain ⟨V', h_arg_5358, h_loc_12910⟩ := RationalBoxApproximation.con_101 (U := X' × Fin 𝒜.z × H) (B := Unit) h_loc_2816 hk h_loc_15886 q _ _
    (fun κ a u b => exists_bounded_projection_code ((u.2.1 : ℕ) < r u.1 κ)
      (finite_support_height_data (𝓦 := 𝒜.period_domain_finite_data) fl (A u.2.2) (fun v t => a (ε (u.1, v)) (eventually_one_le_weighted_norm_sq v u.2 t))) b)
    hg (fun κ a u s => by convert projection_code_indicator_factorization _ _ s) (fun κ a u b h0 h1 => projection_code_eq_zero_of_both_one _ _ h0 h1) h1
    (le_trans (Nat.mul_le_mul_left _ (homogeneous_vanishing_bound_mono (by omega))) h2) h3 hst'
  have : Nonempty H := ⟨0⟩
  have h_loc_5527 : RationalBoxApproximation (𝒜.next 1) c N (Num_100 𝒜.σ₁ (extend_optional_index scaled_pair_sum (X' × Fin 𝒜.z × H) (𝒜.P.i₀ + 𝒜.k))) V'
      fun ω (a : X → Λ → 𝒜.W) => algebraic_independent_of_adjoin_eq_top (q (fun i => ω (.inl i)) a) * ∏ _u : Unit, ∏ o : X',
        (fun x : H → Λ → 𝒜.W => ∏ j : Fin 𝒜.z × H, exists_bounded_projection_code ((j.1 : ℕ) < r o fun i => ω (.inl i))
          (finite_support_height_data (𝓦 := (𝒜.next 1).period_domain_finite_data) fl (A j.2) fun v t => x v (eventually_one_le_weighted_norm_sq v j t)) fun t => ω (.inr ((o, j), t)))
          fun v => a (ε (o, v)) :=
    h_loc_12910.congr fun ω a => by
      rw [Fintype.prod_unique, Fintype.prod_prod_type]
      rfl
  have hA' : ∀ q s v, (𝒜.next 1).period_domain_finite_data.EtaleSolution _ (A q s v) := h_loc_14065
  have h_loc_1921 : ∀ o (ω : R ⊕ (X' × Fin 𝒜.z × H) × (Bool ⊕ Unit) → F),
      ∑ i, uniform_index_bound β ld (r o fun i => ω (.inl i)) (fun i : UniformBounds_1 𝒜.z H => ω (.inr ((o, i.1), i.2))) i ≤
        c' * r o fun i => ω (.inl i) :=
    fun o ω => (sum_uniform_index_bound_le _).trans (Nat.mul_le_mul_right _ (by omega))
  have def_101 : ∀ (_ : Unit) o v (s : (H × G) × Fin 𝒜.z), fin_orthonormal_basis 𝒜.Γ c₁ fun ω : R ⊕ (X' × Fin 𝒜.z × H) × (Bool ⊕ Unit) → F =>
      (∃ b, action_endpoint fl s.1 b = v) ∧ (s.2 : ℕ) <
        ∑ i, uniform_index_bound β ld (r o fun i => ω (.inl i)) (fun i : UniformBounds_1 𝒜.z H => ω (.inr ((o, i.1), i.2))) i := by
    intro _ o v s
    refine ((fin_orthonormal_basis_sum_uniform_bound (β := β) (ld := ld) ((h_arg_6787 o).comp Sum.inl)
      (fun i : UniformBounds_1 𝒜.z H => Sum.inr ((o, i.1), i.2))).map fun n => (∃ b, action_endpoint fl s.1 b = v) ∧ (s.2 : ℕ) < n).mono ?_
    omega
  have ist_100 : ∀ (_ : Unit) o v (i : UniformBounds_1 𝒜.z H ⊕ Option (Fin 𝒜.z × H)),
      fin_orthonormal_basis 𝒜.Γ c₁ fun ω : R ⊕ (X' × Fin 𝒜.z × H) × (Bool ⊕ Unit) → F =>
        coordinate_height_data (𝓦 := (𝒜.next 1).period_domain_finite_data) fl A eventually_one_le_weighted_norm_sq (r o fun i => ω (.inl i)) (fun i : UniformBounds_1 𝒜.z H => ω (.inr ((o, i.1), i.2))) v i := by
    intro _ o v i
    refine (permuted_family_coordinate_bound (𝓦 := (𝒜.next 1).period_domain_finite_data) (β := β) (ld := ld) ((h_arg_6787 o).comp Sum.inl) (fun i : UniformBounds_1 𝒜.z H => Sum.inr ((o, i.1), i.2)) fl A eventually_one_le_weighted_norm_sq v i).mono ?_
    omega
  have h_loc_20591 : ∀ (_ : Unit) o (ω : R ⊕ (X' × Fin 𝒜.z × H) × (Bool ⊕ Unit) → F),
      differential_height_operator_expansion (𝓦 := (𝒜.next 1).period_domain_finite_data) (card H * (card H * card G * (card H * (ld + 1 + 4 * β * card H)) + 4 * card H + 1) *
               ((r o fun i => ω (.inl i)) + 1)) (action_endpoint fl)
        (fun _ => ∑ i, uniform_index_bound β ld (r o fun i => ω (.inl i)) (fun i : UniformBounds_1 𝒜.z H => ω (.inr ((o, i.1), i.2))) i)
        (fun x : H → Λ → 𝒜.W => ∏ j : Fin 𝒜.z × H, exists_bounded_projection_code ((j.1 : ℕ) < r o fun i => ω (.inl i))
          (finite_support_height_data (𝓦 := (𝒜.next 1).period_domain_finite_data) fl (A j.2) fun v t => x v (eventually_one_le_weighted_norm_sq v j t)) fun t => ω (.inr ((o, j), t)))
        (id : (H × G) × Fin 𝒜.z → _)
        (fun v (s : (H × G) × Fin 𝒜.z) => (∃ b, action_endpoint fl s.1 b = v) ∧ (s.2 : ℕ) <
          ∑ i, uniform_index_bound β ld (r o fun i => ω (.inl i)) (fun i : UniformBounds_1 𝒜.z H => ω (.inr ((o, i.1), i.2))) i)
        (coordinate_height_data (𝓦 := (𝒜.next 1).period_domain_finite_data) fl A eventually_one_le_weighted_norm_sq (r o fun i => ω (.inl i))
          fun i : UniformBounds_1 𝒜.z H => ω (.inr ((o, i.1), i.2))) :=
    fun _ o ω => differential_height_of_index_sum_le (𝓦 := (𝒜.next 1).period_domain_finite_data) (r := r o fun i => ω (.inl i)) fl A hA' eventually_one_le_weighted_norm_sq
      (fun i : UniformBounds_1 𝒜.z H => ω (.inr ((o, i.1), i.2))) ((h_loc_1921 o ω).trans (h_ne_zero_640 o _))
  have hU : WeightedIrreducibilityBounds 𝒜.z (2 * card H + card (H × G) + 10) ((H × G) × Fin 𝒜.z) := weighted_bounds_product_fin
  have hC : WeightedIrreducibilityBounds 𝒜.z (2 * card H + card (H × G) + 10) (UniformBounds_1 𝒜.z H ⊕ Option (Fin 𝒜.z × H)) := weighted_bounds_sum_option
  have hrw := RationalBoxApproximation.weighted_coloring_bound (𝒜 := 𝒜.next 1) (Q := Unit) (local_valuation_ring := X') (linear_projection_condition := H) (P := H × G) (en := action_endpoint fl)
    (U := (H × G) × Fin 𝒜.z) (C' := UniformBounds_1 𝒜.z H ⊕ Option (Fin 𝒜.z × H)) (c₁ := c₁)
    (c₂ := 2 * card H + card (H × G) + 10)
    (N' := card H * (card H * card G * (card H * (ld + 1 + 4 * β * card H)) + 4 * card H + 1) * N')
    hU hC (fun _ v o => ε (o, v)) (fun _ v o o' e => by simpa using ε.injective e) id
    (m := fun _ o ω => card H * (card H * card G * (card H * (ld + 1 + 4 * β * card H)) + 4 * card H + 1) *
      ((r o fun i => ω (.inl i)) + 1))
    (ld := fun _ o ω _ => ∑ i, uniform_index_bound β ld (r o fun i => ω (.inl i)) (fun i : UniformBounds_1 𝒜.z H => ω (.inr ((o, i.1), i.2))) i)
    (g := fun _ o ω (x : H → Λ → 𝒜.W) => ∏ j : Fin 𝒜.z × H, exists_bounded_projection_code ((j.1 : ℕ) < r o fun i => ω (.inl i))
          (finite_support_height_data (𝓦 := (𝒜.next 1).period_domain_finite_data) fl (A j.2) fun v t => x v (eventually_one_le_weighted_norm_sq v j t)) fun t => ω (.inr ((o, j), t)))
    (lv := fun _ o ω v (s : (H × G) × Fin 𝒜.z) => (∃ b, action_endpoint fl s.1 b = v) ∧ (s.2 : ℕ) <
          ∑ i, uniform_index_bound β ld (r o fun i => ω (.inl i)) (fun i : UniformBounds_1 𝒜.z H => ω (.inr ((o, i.1), i.2))) i)
    (op' := fun _ o ω => coordinate_height_data (𝓦 := (𝒜.next 1).period_domain_finite_data) fl A eventually_one_le_weighted_norm_sq (r o fun i => ω (.inl i))
          fun i : UniformBounds_1 𝒜.z H => ω (.inr ((o, i.1), i.2)))
    (ProjectiveBoxChart := fun ω (a : X → Λ → 𝒜.W) => algebraic_independent_of_adjoin_eq_top (q (fun i => ω (.inl i)) a))
    (V := V') (c := c) (N := N) (PairedRepresentationBounds := Num_100 𝒜.σ₁ (extend_optional_index scaled_pair_sum (X' × Fin 𝒜.z × H) (𝒜.P.i₀ + 𝒜.k)))
    def_101 ist_100 h_loc_20591 (fun ω hω => by
      rw [Fintype.sum_unique, ← Finset.mul_sum]
      exact Nat.mul_le_mul_left _ (hN' _ (Num_100.prime_power_window_inl hω))) h_loc_5527
  have parabolic_lie_automorphism_exp_of_nilpotent_ad : card H * (card H * card G * (card H * (ld + 1 + 4 * β * card H)) + 4 * card H + 1) ≤ c' := by
    rw [← hc', hn₁, hL]; omega
  refine ⟨R ⊕ (X' × Fin 𝒜.z × H) × (Bool ⊕ Unit), Λ ⊕ (Unit × H) × ((H × G) × Fin 𝒜.z), inferInstance,
    inferInstance, extend_optional_index scaled_pair_sum (X' × Fin 𝒜.z × H) (𝒜.P.i₀ + 𝒜.k), V', Sum.inl, Sum.inl,
    fun o ω => ∑ i, uniform_index_bound β ld (r o fun i => ω (.inl i)) (fun i : UniformBounds_1 𝒜.z H => ω (.inr ((o, i.1), i.2))) i,
    fun v s => .inr (((), v), s), ?_, h_arg_5358, fun ω hω => Num_100.prime_power_window_inl hω, fun o => ?_, fun o ω => h_loc_1921 o ω,
    fun ω hω => ?_, ?_⟩
  · simp only [Fintype.card_sum, Fintype.card_prod, Fintype.card_fin, Fintype.card_bool, Fintype.card_unit, hX]
    apply le_of_eq; ring
  · refine (fin_orthonormal_basis_sum_uniform_bound (β := β) (ld := ld) ((h_arg_6787 o).comp Sum.inl)
      (fun i : UniformBounds_1 𝒜.z H => Sum.inr ((o, i.1), i.2))).mono ?_
    omega
  · refine (sum_sq_window_le (β := β) (ld := ld) hω (fun o => r o fun i => ω (.inl i))
      fun o => le_trans (Nat.le_mul_of_pos_left _ (by omega)) (h_ne_zero_640 o _)).trans ?_
    exact Nat.add_le_add_left (Nat.mul_le_mul_right _ (by omega)) _
  · refine (hrw.mono ?_ (Nat.add_le_add_left (Nat.mul_le_mul_right _ parabolic_lie_automorphism_exp_of_nilpotent_ad) _)).congr fun ω a => ?_
    · rw [show card (Unit × H) = card H by simp]; omega
    · rw [indicator_mul_indicator]
      exact indicator_congr ⟨fun h => ⟨h.1, fun _ o => h.2 o⟩, fun h => ⟨h.1, fun o => h.2 () o⟩⟩

end FiniteFamilies_5

end
end Ari_102.PolynomialEliminationData.dedekind_bound_1
