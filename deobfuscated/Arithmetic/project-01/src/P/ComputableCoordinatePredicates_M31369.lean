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
    (hf : ∀ j n t, f j n t ≤ L) : fin_orthonormal_basis Γ (2 * c + 2 * (c' + L) + 410) fun ω => ∑ j, f j (ν ω) (ω (r j)) :=
  (h.sum' (fun j => some (r j)) f (hι.mono (Nat.le_add_right _ L)) le_rfl
    (fun n b => (sum_le_card_nsmul _ _ _ fun j _ => hf j n _).trans (int_cast_matrix_mul hι (le_pow_self L)))
    (padic_matrix_norm_le_one (c := 0) zero_le)).mono ((int_cast_matrix_mul (le_pow_self 2) le_rfl).trans (padic_matrix_norm_le_one (by omega))) le_rfl

lemma weighted_irreducibility_uniform_bounds : WeightedIrreducibilityBounds z (card H + 4) (UniformBounds_1 z H) :=
  (WeightedIrreducibilityBounds.witt_filtration_finset_prod (WeightedIrreducibilityBounds.witt_filtration_finset_prod WeightedIrreducibilityBounds.fin (WeightedIrreducibilityBounds.algebraic_relation_of_cofinite_specializations H)) (WeightedIrreducibilityBounds.algebraic_relation_of_cofinite_specializations (Bool ⊕ Unit))).mono (by simp; omega)

lemma support_complexity_bound_le (h β ld : ℕ) (s : finite_support_data) : support_complexity_bound h β ld s ≤ ld + 1 + 2 * β * h := by
  cases s <;> simp [support_complexity_bound]

variable {r : (R → F) → ℕ} (hr : fin_orthonormal_basis Γ c r) (evaluate_at : UniformBounds_1 z H → R)
include hr

lemma fin_orthonormal_basis_sum_uniform_bound : fin_orthonormal_basis Γ (2 * c + 2 * (card H + 4 + (ld + 1 + 2 * β * card H)) + 410)
    fun ω => ∑ i, uniform_index_bound β ld (r ω) (fun i => ω (evaluate_at i)) i :=
  fin_orthonormal_basis_weighted_sum hr evaluate_at (fun i n t => if i.1.1 < n ∧ t = 1 then support_complexity_bound (card H) β ld (three_term_support i.2) else 0) weighted_irreducibility_uniform_bounds
    fun i n t => by split_ifs; exacts [support_complexity_bound_le .., zero_le]

lemma exceptional_integer_coordinate_bound (i : UniformBounds_1 z H) : fin_orthonormal_basis Γ (2 * c + 2 * (card H + 4 + (ld + 1 + 2 * β * card H)) + 410)
    fun ω => exists_common_exceptional_integer (uniform_index_bound β ld (r ω) fun i => ω (evaluate_at i)) i :=
  fin_orthonormal_basis_weighted_sum hr evaluate_at (fun i' n t => if Fintype.equivFin _ i' < Fintype.equivFin _ i then
    (if i'.1.1 < n ∧ t = 1 then support_complexity_bound (card H) β ld (three_term_support i'.2) else 0) else 0) weighted_irreducibility_uniform_bounds
    fun i n t => by split_ifs; exacts [support_complexity_bound_le .., zero_le, zero_le]

lemma arithmetic_reduction_coordinate_bound (i : Option (Fin z × H)) : fin_orthonormal_basis Γ (2 * c + 2 * card H + 2000) fun ω => reduction_of_canonical_height_hypotheses (r ω) (fun i => ω (evaluate_at i)) i := by
  rcases i with _ | j
  · have h := (hr.lie_102 evaluate_at (fun i n t => ¬ i.1.1 < n ∧ t = 1) weighted_irreducibility_uniform_bounds).map (· ≠ 0)
    exact (h.mono (by omega)).congr fun ω => by simp [reduction_of_canonical_height_hypotheses]
  · exact ((hr.exi_114 (fin_orthonormal_basis.wei_100 fun t => fin_orthonormal_basis.relative_differential_annulus_bound (evaluate_at (j, t)))).map fun s => j.1 < s.1 ∧ ¬ ternary_coordinate_condition s.2).mono
      (by simp; omega)

lemma permuted_family_coordinate_bound (fl : G → Equiv.Perm H) (A : H → finite_family_index_3 𝓦.W H G β ld) (eventually_one_le_weighted_norm_sq : H → Fin z × H → Bool × Fin β → Λ)
    (v : H) (i : UniformBounds_1 z H ⊕ Option (Fin z × H)) : fin_orthonormal_basis Γ (3 * c + 2 * (card H + (ld + 1 + 2 * β * card H)) + 2000)
    fun ω => coordinate_height_data fl A eventually_one_le_weighted_norm_sq (r ω) (fun i => ω (evaluate_at i)) v i := by
  rcases i with i | i
  · exact (((hr.exi_114 (fin_orthonormal_basis.relative_differential_annulus_bound (evaluate_at i))).exi_114 (exceptional_integer_coordinate_bound (β := β) (ld := ld) hr evaluate_at i)).map fun s =>
      differential_height_of_vector (z := z) (divided_difference_bound fl) (fun v w => A i.1.2 (three_term_support i.2) v fun l => w (l.map (eventually_one_le_weighted_norm_sq v i.1) id))
        (i.1.1 < s.1.1 ∧ s.1.2 = 1) s.2 v).mono (by omega)
  · exact ((arithmetic_reduction_coordinate_bound hr evaluate_at i).map fun (s : Prop) (_ : Λ ⊕ (H × G) × Fin z → 𝓦.W) => (algebraic_independent_of_adjoin_eq_top (¬ s) : DifferentialHeightData)).mono (by omega)
end bounded_labels_of_atlas

section filtration_pair_component
variable {R U X' H : Type} [Fintype R] [Fintype U] [Fintype X'] [Fintype H] {scaled_pair_sum : R → Option (ℕ × Bool)}
  {σ i z : ℕ}

abbrev extend_optional_index (scaled_pair_sum : R → Option (ℕ × Bool)) (U : Type) (i : ℕ) : R ⊕ U × (Bool ⊕ Unit) → Option (ℕ × Bool) :=
  Sum.elim scaled_pair_sum fun r => r.2.elim (fun c => some (i, c)) fun _ => none

lemma prime_power_window_restrict_left {ω} (h : Num_100 σ (extend_optional_index scaled_pair_sum U i) ω) : Num_100 σ scaled_pair_sum fun r => ω (.inl r) := fun j =>
  le_trans (card_le_card_of_injOn Sum.inl (fun r hr => by simpa using hr) Sum.inl_injective.injOn) (h j)

lemma window_bool_fiber_le_sigma {ω} (h : Num_100 σ (extend_optional_index scaled_pair_sum U i) ω) (c : Bool) : o097893 (fun u : U => ω (.inr (u, .inl c)) = 1) ≤ σ :=
  le_trans (card_le_card_of_injOn (fun u => .inr (u, .inl c)) (fun r hr => by simpa using hr)
    fun _ _ _ _ e => by simpa using e) (h (i, c))

lemma sum_lattice_heights_le_twice_sigma {ω} (h : Num_100 σ (extend_optional_index scaled_pair_sum (X' × Fin z × H) i) ω) (r : X' → ℕ) :
    ∑ o, lattice_height_data_1 (r o) (fun i : UniformBounds_1 z H => ω (.inr ((o, i.1), i.2))) ≤ 2 * σ := by
  have k : ∀ o, lattice_height_data_1 (r o) (fun i : UniformBounds_1 z H => ω (.inr ((o, i.1), i.2))) ≤
      ∑ c : Bool, o097893 fun j : Fin z × H => ω (.inr ((o, j), .inl c)) = 1 := fun o =>
    (bounded_lift_relation_mono fun _ h => h.2).trans_eq (by simp only [count_eq_sum_indicator]; exact Fintype.sum_prod_type_right _)
  refine (sum_le_sum fun o _ => k o).trans ?_
  rw [sum_comm]
  refine (sum_le_card_nsmul _ _ σ fun c _ => ?_).trans_eq (by simp)
  exact (count_prod_eq_sum fun u : X' × Fin z × H => ω (.inr (u, .inl c)) = 1).ge.trans (window_bool_fiber_le_sigma h c)

lemma sum_sq_window_le {β ld : ℕ} {ω} (h : Num_100 σ (extend_optional_index scaled_pair_sum (X' × Fin z × H) i) ω) (r : X' → ℕ) (hr : ∀ o, r o ≤ z) :
    ∑ o, (∑ j, uniform_index_bound β ld (r o) (fun i : UniformBounds_1 z H => ω (.inr ((o, i.1), i.2))) j) ^ 2 ≤
      2 * ∑ o, (r o * card H * (ld + 1)) ^ 2 + 8 * card H * (2 * β * card H) ^ 2 * (z * σ) := by
  have k := sum_lattice_heights_le_twice_sigma h r
  calc _ ≤ ∑ o, (2 * (r o * card H * (ld + 1)) ^ 2 + 4 * card H * (2 * β * card H) ^ 2 * z *
        lattice_height_data_1 (r o) fun i : UniformBounds_1 z H => ω (.inr ((o, i.1), i.2))) := sum_le_sum fun o _ => by
        refine ((Nat.pow_le_pow_left (residue_model_sum_bound _) 2).trans add_sq_le).trans ?_
        have := (sum_lattice_height_sq_le (r := r o) fun i : UniformBounds_1 z H => ω (.inr ((o, i.1), i.2))).trans
          (Nat.mul_le_mul_right 2 (Nat.mul_le_mul_right _ (hr o)))
        generalize lattice_height_data_1 (r o) (fun i : UniformBounds_1 z H => ω (.inr ((o, i.1), i.2))) = f at this ⊢
        rw [mul_add, mul_pow _ f]
        have := Nat.mul_le_mul_left (2 * (2 * β * card H) ^ 2 * f) this
        nlinarith
    _ ≤ _ := by
        rw [sum_add_distrib, ← mul_sum, ← mul_sum]
        exact Nat.add_le_add_left ((Nat.mul_le_mul_left _ k).trans_eq (by ring)) _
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
  obtain ⟨L, hL⟩ : ∃ L, L = card H * (ld + 1 + 4 * β * card H) := ⟨_, rfl⟩
  obtain ⟨n₁, hn₁⟩ : ∃ n₁, n₁ = card H * (card H * card G * L + 4 * card H + 1) := ⟨_, rfl⟩
  obtain ⟨c₁, hc₁⟩ : ∃ c₁, c₁ = 3 * c + 2 * (card H + (ld + 1 + 2 * β * card H)) + 2000 := ⟨_, rfl⟩
  obtain ⟨c', hc'⟩ : ∃ c', c' = c + c₁ + 4 * card H + card (H × G) + 20 + L + n₁ +
    8 * card H * (2 * β * card H) ^ 2 := ⟨_, rfl⟩
  refine ⟨c', by omega, fun 𝒜 X X' R Λ _ _ _ _ ε scaled_pair_sum V q r eventually_one_le_weighted_norm_sq N N' ok hk hH hR hr hz h1 h2 hN h => ?_⟩
  choose A hA hA' using hH
  have hX : card X = card X' * card H := by rw [← Fintype.card_congr ε, Fintype.card_prod]
  have hU : card (X' × Fin 𝒜.z × H) = card X * 𝒜.z := by simp [hX]; ring
  have coordinate_height_bound_one : 𝒜.z ≤ 𝒜.Γ.hom_100 c' := ((pow_one _).ge.trans pow_le_homogeneous_vanishing_bound).trans (homogeneous_vanishing_bound_mono (by omega))
  obtain ⟨V', hR', s1⟩ := RationalBoxApproximation.con_101 (U := X' × Fin 𝒜.z × H) (B := Unit) ok hk hR q
    (fun κ a u => u.2.1 < r u.1 κ → ∀ v t, a (ε (u.1, v)) (eventually_one_le_weighted_norm_sq v u.2 (true, t)) =
      a (ε (u.1, v + u.2.2)) (eventually_one_le_weighted_norm_sq (v + u.2.2) u.2 (false, t)))
    (fun κ a u s => if u.2.1 < r u.1 κ then
      finite_support_height_data (𝓦 := (𝒜.next 1).period_domain_finite_data) fl (A u.2.2) (fun v t => a (ε (u.1, v)) (eventually_one_le_weighted_norm_sq v u.2 t)) s else algebraic_independent_of_adjoin_eq_top (s = none))
    (fun κ a u => exists_bounded_projection_code (u.2.1 < r u.1 κ)
      (finite_support_height_data (𝓦 := (𝒜.next 1).period_domain_finite_data) fl (A u.2.2) fun v t => a (ε (u.1, v)) (eventually_one_le_weighted_norm_sq v u.2 t)))
    (fun κ a u => by
      by_cases hu : u.2.1 < r u.1 κ
      · simp only [hu, ite_true, forall_const]
        exact ok.1 ▸ hA u.2.2 fun v t => a (ε (u.1, v)) (eventually_one_le_weighted_norm_sq v u.2 t)
      · simpa only [hu, ite_false, false_imp_iff] using IndicatorDecomposition.prime_measure_scale_estimate 𝒜.p)
    (fun κ a u s => by convert projection_code_indicator_factorization _ _ s) (fun κ a u b => projection_code_eq_zero_of_both_one _ _) h1
    ((Nat.mul_le_mul_left _ (homogeneous_vanishing_bound_mono (by omega))).trans h2) (hU ▸ (Nat.mul_le_mul_left _ coordinate_height_bound_one).trans h2)
    (h.congr fun κ a => by simp only [prod_indicator_eq_indicator_forall, indicator_mul_indicator, ComputableCoordinatePredicates, Prod.forall])
  let evaluate_at : X' → UniformBounds_1 𝒜.z H → R ⊕ (X' × Fin 𝒜.z × H) × (Bool ⊕ Unit) := fun o i => .inr ((o, i.1), i.2)
  let M : X' → (R ⊕ (X' × Fin 𝒜.z × H) × (Bool ⊕ Unit) → F) → ℕ := fun o ω =>
    ∑ i, uniform_index_bound β ld (r o fun i => ω (.inl i)) (fun i => ω (evaluate_at o i)) i
  have hM : ∀ o ω, M o ω ≤ c' * r o fun i => ω (.inl i) := fun o ω =>
    (sum_uniform_index_bound_le _).trans (Nat.mul_le_mul_right _ (by omega))
  have h_loc_14723 : ∀ o, fin_orthonormal_basis 𝒜.Γ c₁ (M o) := fun o => (fin_orthonormal_basis_sum_uniform_bound ((hr o).comp Sum.inl) (evaluate_at o)).mono (by omega)
  have s2 := RationalBoxApproximation.weighted_coloring_bound (𝒜 := 𝒜.next 1) (Q := Unit) (en := action_endpoint fl) (c₂ := 2 * card H + card (H × G) + 10)
    (U := (H × G) × Fin 𝒜.z) (C' := UniformBounds_1 𝒜.z H ⊕ Option (Fin 𝒜.z × H)) (N' := n₁ * N')
    (ProjectiveBoxChart := fun ω a => algebraic_independent_of_adjoin_eq_top (q (fun i => ω (.inl i)) a)) ((WeightedIrreducibilityBounds.witt_filtration_finset_prod (WeightedIrreducibilityBounds.algebraic_relation_of_cofinite_specializations _) WeightedIrreducibilityBounds.fin).mono (by omega))
    ((WeightedIrreducibilityBounds.pol_100 weighted_irreducibility_uniform_bounds (show WeightedIrreducibilityBounds 𝒜.z (1 + card H + 0 + 1) (Option (Fin 𝒜.z × H)) by
      rw [WeightedIrreducibilityBounds, Fintype.card_option]
      exact normalized_inverse_data_add_1 (c := 1 + card H) (c' := 0) (WeightedIrreducibilityBounds.witt_filtration_finset_prod WeightedIrreducibilityBounds.fin (WeightedIrreducibilityBounds.algebraic_relation_of_cofinite_specializations H)) (pow_zero _).ge)).mono (by omega))
    (fun _ v o => ε (o, v)) (fun _ _ _ _ h => congrArg Prod.fst (ε.injective h)) id
    (fun _ o v s => (h_loc_14723 o).map fun m => (∃ c, action_endpoint fl s.1 c = v) ∧ s.2 < m)
    (fun _ o v i => hc₁ ▸ permuted_family_coordinate_bound (𝓦 := (𝒜.next 1).period_domain_finite_data) ((hr o).comp Sum.inl) (evaluate_at o) fl A eventually_one_le_weighted_norm_sq v i)
    (fun _ o ω => differential_height_of_index_sum_le (𝓦 := (𝒜.next 1).period_domain_finite_data) fl A hA' eventually_one_le_weighted_norm_sq (fun i => ω (evaluate_at o i)) ((hM o ω).trans (hz ..)))
    (fun ω hω => by
      rw [Fintype.sum_unique, ← hL, ← hn₁, ← mul_sum]
      exact Nat.mul_le_mul_left _ (hN _ (prime_power_window_restrict_left hω)))
    (s1.congr fun ω a => by simp only [Fintype.prod_unique, Fintype.prod_prod_type (α₁ := X')]; rfl)
  refine ⟨_, _, _, _, _, V', Sum.inl, Sum.inl, M, fun v s => .inr (((), v), s), ?_, hR', fun ω => prime_power_window_restrict_left,
    fun o => (h_loc_14723 o).mono (by omega), hM, fun ω hω => ?_,
    (s2.mono ?_ (Nat.add_le_add_left (Nat.mul_le_mul_right _ (by omega)) _)).congr fun ω a => ?_⟩
  · rw [Fintype.card_sum, Fintype.card_prod _ (Bool ⊕ Unit), hU]; simp; ring_nf; rfl
  · exact (sum_sq_window_le hω _ fun o => (Nat.le_mul_of_pos_left _ (by omega)).trans (hz o _)).trans
      (Nat.add_le_add_left (Nat.mul_le_mul_right _ (by omega)) _)
  · rw [Fintype.card_prod Unit, Fintype.card_unit]; omega
  · simp only [indicator_mul_indicator, Unique.forall_iff, id]; rfl

end FiniteFamilies_5

end
end Ari_102.PolynomialEliminationData.dedekind_bound_1
