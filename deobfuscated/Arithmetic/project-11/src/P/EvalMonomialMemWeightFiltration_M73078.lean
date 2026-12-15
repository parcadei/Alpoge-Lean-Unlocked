import P.NumberFieldPolynomialProperty_M87160
import P.HermitianPairingEqTwiceNormSq_M04901
import P.RealPlaceFactorEq_M33131

section

noncomputable section
namespace ExplicitBounds_1.ArithmeticGrowth
open scoped BigOperators
open Ari_102 Ari_102.Pri_101.PolynomialElimination_2 MvPolynomial
open Ari_102.Pri_101 (BoundedLatticePairs)

private theorem weight_neg_monomial_index {σ : Type} (w : σ → ℕ) (a : σ →₀ ℕ) :
    Finsupp.weight (fun v => -(w v : ℤ)) a = -(Finsupp.weight w a : ℤ) := by
  rw [← MultivariatePolynomial_2.weight_int_cast]
  simp [Finsupp.weight_apply, Finsupp.sum, Finset.sum_neg_distrib]

private theorem weight_integer_scale {σ : Type} (c : ℤ) (w : σ → ℕ) (a : σ →₀ ℕ) :
    Finsupp.weight (fun v => c * (w v : ℤ)) a = c * (Finsupp.weight w a : ℤ) := by
  rw [← MultivariatePolynomial_2.weight_int_cast]
  simp [Finsupp.weight_apply, Finsupp.sum, Finset.mul_sum, mul_left_comm]

private theorem mem_negative_weight_filtration_zero {σ K : Type} [CommRing K] (w : σ → ℕ) (P : MvPolynomial σ K) :
    P ∈ (MultivariatePolynomial_2.weighted_polynomial_filtration_1 K fun v => -(w v : ℤ)).F 0 :=
  MultivariatePolynomial_2.mem_weight_filtration_iff_1.2 fun a _ => by rw [weight_neg_monomial_index]; exact neg_nonpos.2 (Int.natCast_nonneg _)

section degrees
variable {p : ℕ} [Fact p.Prime] {ι : Type} {dep : ι → ℕ} {K : Type} [CommRing K]

theorem weight_add_1 (ω₁ ω₂ : ι → ℝ) (a : Mat_100 dep) :
    finrank_adjoin_le_card_of_galois_labels p (fun l => ω₁ l + ω₂ l) a = finrank_adjoin_le_card_of_galois_labels p ω₁ a + finrank_adjoin_le_card_of_galois_labels p ω₂ a := by
  induction a using Finsupp.induction_linear with
  | zero => simp [finrank_adjoin_le_card_of_galois_labels]
  | add a b ha hb => rw [support_partial_degree_add, support_partial_degree_add, support_partial_degree_add, ha, hb]; ring
  | single v c => simp only [finrank_adjoin_le_card_of_galois_labels, Finsupp.weight_single, nsmul_eq_mul]; ring

omit [Fact p.Prime] in
private theorem eval_monomial_mem_weight_filtration {S : Type} [CommRing S] [Algebra K S] (Φ : MultivariatePolynomial_2.Mri_100 S)
    (hK : ∀ c : K, algebraMap K S c ∈ Φ.F 0) (u : RelationTerm dep → ℤ) (z : WittCoordinateLift p ι S)
    (hz : ∀ v : RelationTerm dep, (z v.1.1).coeff v.1.2 ∈ Φ.F (u v)) (a : Mat_100 dep) :
    ev K dep z (monomial a 1) ∈ Φ.F (Finsupp.weight u a) :=
  MultivariatePolynomial_2.Mri_100.eval_mem_complexity_filtration Φ hK u _ _ _ (fun v _ => hz v) fun b hb => by
    rw [Finset.mem_singleton.1 (support_monomial_subset hb)]

variable [DecidableEq ι] {n : ℕ}

theorem weighted_exponent_sum (hn : ∀ l, dep l ≤ n) (T : Finset ι) (a : Mat_100 dep) :
    finrank_adjoin_le_card_of_galois_labels p (coeff_eq_zero_of_deriv_eq_one_of_sum_eq_zero T) a = Finsupp.weight (weighted_monomial_index p n T) a * ((p : ℝ) / (p : ℝ) ^ n) := by
  have hp : (p : ℝ) ^ n ≠ 0 := pow_ne_zero _ (Nat.cast_ne_zero.2 (Fact.out : p.Prime).ne_zero)
  rw [mul_div_assoc', weight_mul_prime_eq hn T a, mul_div_cancel_right₀ _ hp]

private theorem filtration_rescale_bound (hn : ∀ l, dep l ≤ n) (T : Finset ι) {x : ℕ} {P : Pol_101 K dep}
    (h : P ∈ (MultivariatePolynomial_2.weighted_polynomial_filtration_1 K fun v => -(weighted_monomial_index p n T v : ℤ)).F (-(x : ℤ))) :
    P ∈ weighted_polynomial_submodule_1 p dep K (coeff_eq_zero_of_deriv_eq_one_of_sum_eq_zero T) (x * ((p : ℝ) / (p : ℝ) ^ n)) :=
  mem_filtration_iff_support.2 fun b hb => by
    have hb' := MultivariatePolynomial_2.mem_weight_filtration_iff_1.1 h b hb
    rw [weight_neg_monomial_index, neg_le_neg_iff] at hb'
    rw [weighted_exponent_sum hn]
    gcongr
    exact_mod_cast hb'

end degrees

section exists_universal_chart_overlap
variable (p : ℕ) [Fact p.Prime] {τ : Type} {dep : τ → ℕ} {n : ℕ}

private theorem relation_coeff_eq_variable_1 (l : τ) {j : ℕ} (hj : j < dep l) :
    (exists_universal_support_polynomial p dep (PrimeLocalAnalysis.padic_matrix_set_transform p) l).coeff j = X (⟨(l, j), hj⟩ : RelationTerm dep) := by
  simp [exists_universal_support_polynomial, hj]
  rfl

private theorem support_polynomial_coeff_eq_zero (l : τ) {j : ℕ} (hj : dep l ≤ j) :
    (exists_universal_support_polynomial p dep (PrimeLocalAnalysis.padic_matrix_set_transform p) l).coeff j = 0 := by
  simp [exists_universal_support_polynomial, not_lt.2 hj]

variable [DecidableEq τ]

private theorem witt_filtration_monotone_2 (T : Finset τ) (y : WittCoordinateLift p τ (PrimeLocalAnalysis.padic_matrix_set_transform p)) :
    Monotone (witt_complexity_filtration dep (PrimeLocalAnalysis.padic_matrix_set_transform p) n T y).F :=
  fun _ _ h _ hP => AddSubgroup.mem_comap.2 (MultivariatePolynomial_2.monotone_weight_filtration _ h (AddSubgroup.mem_comap.1 hP))

private theorem filtration_zero_inclusion (T : Finset τ) (y : WittCoordinateLift p τ (PrimeLocalAnalysis.padic_matrix_set_transform p))
    (P : Pol_101 (PrimeLocalAnalysis.padic_matrix_set_transform p) dep) : P ∈ (witt_complexity_filtration dep (PrimeLocalAnalysis.padic_matrix_set_transform p) n T y).F 0 :=
  AddSubgroup.mem_comap.2 (mem_negative_weight_filtration_zero _ _)

variable [Fintype τ]

private theorem universal_support_coeff_condition (l : τ) (hl : dep l = n) (m : ℕ) :
    MultivariatePolynomial_2.witt_coefficient_condition (witt_coefficient_filtration p dep (PrimeLocalAnalysis.padic_matrix_set_transform p) n Finset.univ) 1 m (exists_universal_support_polynomial p dep (PrimeLocalAnalysis.padic_matrix_set_transform p) l) := by
  simpa [hl] using witt_coeff_universal_support (p := p) (K := PrimeLocalAnalysis.padic_matrix_set_transform p) (dep := dep) (n := n) .univ l m

private theorem universal_polynomial_weight_bound (l : τ) (hl : dep l = n) (m : ℕ) :
    MultivariatePolynomial_2.witt_coefficient_condition (MultivariatePolynomial_2.weighted_polynomial_filtration_1 (PrimeLocalAnalysis.padic_matrix_set_transform p) fun v : RelationTerm dep => -(weighted_monomial_index p n Finset.univ v : ℤ)) (-1) m
      (exists_universal_support_polynomial p dep (PrimeLocalAnalysis.padic_matrix_set_transform p) l) := by
  intro j _
  by_cases hj : j < dep l
  · rw [relation_coeff_eq_variable_1 p l hj, show -1 * (p : ℤ) ^ j = -(weighted_monomial_index p n .univ ⟨(l, j), hj⟩ : ℤ) by
      simp [weighted_monomial_index, hl]]
    exact MultivariatePolynomial_2.variable_mem_weighted_polynomial_filtration _ _
  · rw [support_polynomial_coeff_eq_zero p l (not_lt.1 hj)]; exact zero_mem _

end exists_universal_chart_overlap

section split
variable {ι κ φ : Type} [Fintype ι] [Fintype κ] [Fintype φ] [DecidableEq κ] {n s : ℕ}
  (p : ℕ) [Fact p.Prime]

variable (κ n) in
def tagged_variable_weight : Bool × κ → ℕ := fun _ => n

variable (κ) in
def signed_index_set : Finset (Bool × κ) := Finset.univ.filter fun eval_eq_zero_of_aeval_eq_zero_of_indep => eval_eq_zero_of_aeval_eq_zero_of_indep.1 = false

variable (κ) in
def signed_indices_1 : Finset (Bool × κ) := Finset.univ.filter fun eval_eq_zero_of_aeval_eq_zero_of_indep => eval_eq_zero_of_aeval_eq_zero_of_indep.1 = true

variable (φ n s) in
def finite_ball_atlas (ρ : κ → MvPolynomial ι ℤ) :
    WittCoordinateLift p (Bool × κ) (Pol_101 (PrimeLocalAnalysis.padic_matrix_set_transform p) (finite_ball_iteration_bound ι κ φ n s)) := fun eval_eq_zero_of_aeval_eq_zero_of_indep =>
  if eval_eq_zero_of_aeval_eq_zero_of_indep.1 then aeval (fun m => exists_universal_support_polynomial p (finite_ball_iteration_bound ι κ φ n s) (PrimeLocalAnalysis.padic_matrix_set_transform p) (.inl m)) (ρ eval_eq_zero_of_aeval_eq_zero_of_indep.2) -
      exists_universal_support_polynomial p (finite_ball_iteration_bound ι κ φ n s) (PrimeLocalAnalysis.padic_matrix_set_transform p) (.inr (.inl eval_eq_zero_of_aeval_eq_zero_of_indep.2))
  else exists_universal_support_polynomial p (finite_ball_iteration_bound ι κ φ n s) (PrimeLocalAnalysis.padic_matrix_set_transform p) (.inr (.inl eval_eq_zero_of_aeval_eq_zero_of_indep.2))

private theorem neg_weighted_monomial_bound (ρ : κ → MvPolynomial ι ℤ)
    (v : RelationTerm (tagged_variable_weight κ n)) :
    (finite_ball_atlas φ n s p ρ v.1.1).coeff v.1.2 ∈
      (MultivariatePolynomial_2.weighted_polynomial_filtration_1 (PrimeLocalAnalysis.padic_matrix_set_transform p) fun w : RelationTerm (finite_ball_iteration_bound ι κ φ n s) =>
        -(weighted_monomial_index p n (compatible_prime_families (ι := ι) (φ := φ) (s := s) κ) w : ℤ)).F
        (-(weighted_monomial_index p n (signed_index_set κ) v : ℤ)) := by
  obtain ⟨⟨⟨b, c⟩, j⟩, hj⟩ := v
  cases b
  · have hj' : j < finite_ball_iteration_bound ι κ φ n s (.inr (.inl c)) := hj
    have hw : (weighted_monomial_index p n (signed_index_set κ) ⟨((false, c), j), hj⟩ : ℤ) =
        weighted_monomial_index p n (compatible_prime_families (ι := ι) (φ := φ) (s := s) κ) ⟨(.inr (.inl c), j), hj'⟩ := by
      have h1 : (false, c) ∈ signed_index_set κ := by simp [signed_index_set]
      have h2 : (.inr (.inl c) : PrimeFamilyCompatibility ι κ φ s) ∈ compatible_prime_families κ := by simp [compatible_prime_families]
      simp only [weighted_monomial_index, h1, h2, ↓reduceIte]
      rfl
    rw [hw, show (finite_ball_atlas φ n s p ρ (false, c)).coeff j = X ⟨(.inr (.inl c), j), hj'⟩ from
      relation_coeff_eq_variable_1 p _ hj']
    exact MultivariatePolynomial_2.variable_mem_weighted_polynomial_filtration _ _
  · rw [show (weighted_monomial_index p n (signed_index_set κ) ⟨((true, c), j), hj⟩ : ℤ) = 0 by simp [weighted_monomial_index, signed_index_set]]
    exact mem_negative_weight_filtration_zero _ _

private theorem indexed_coeff_mem_witt_filtration (hn : 0 < n) {k : ℕ} (z : ι → ℤ)
    (ρ : κ → MvPolynomial ι ℤ) (u : ℕ → φ → MvPolynomial ι ℤ) (i : Fin s)
    (g : ι → Fin (finite_type_polynomial_complexity_bound ι n s k + 1)) (v : RelationTerm (tagged_variable_weight κ n)) :
    (finite_ball_atlas φ n s p ρ v.1.1).coeff v.1.2 ∈
      (witt_complexity_filtration (finite_ball_iteration_bound ι κ φ n s) (PrimeLocalAnalysis.padic_matrix_set_transform p) n (level_indices κ i)
        (integer_witt_lift p _ (pointed_extension_substitution (s := s) (k := k) n z ρ u (.inr (.inr (i, g)))))).F
        (-(weighted_monomial_index p n (signed_indices_1 κ) v : ℤ)) := by
  let y := integer_witt_lift p (PrimeLocalAnalysis.padic_matrix_set_transform p) (pointed_extension_substitution (s := s) (k := k) n z ρ u (.inr (.inr (i, g))))
  obtain ⟨⟨⟨b, c⟩, j⟩, hj⟩ := v
  cases b
  · rw [show (weighted_monomial_index p n (signed_indices_1 κ) ⟨((false, c), j), hj⟩ : ℤ) = 0 by simp [weighted_monomial_index, signed_indices_1]]
    exact filtration_zero_inclusion p _ _ _
  let exists_residue_unit_generator := WittCoordinateLift.map (C : PrimeLocalAnalysis.padic_matrix_set_transform p →+* Pol_101 (PrimeLocalAnalysis.padic_matrix_set_transform p) (finite_ball_iteration_bound ι κ φ n s)) y
  have hU : ∀ l ∈ level_indices κ i, finite_ball_iteration_bound ι κ φ n s l = n →
      MultivariatePolynomial_2.witt_coefficient_condition (witt_complexity_filtration (finite_ball_iteration_bound ι κ φ n s) (PrimeLocalAnalysis.padic_matrix_set_transform p) n (level_indices κ i) y) (-1) (n - 1)
        (exists_universal_support_polynomial p (finite_ball_iteration_bound ι κ φ n s) (PrimeLocalAnalysis.padic_matrix_set_transform p) l - exists_residue_unit_generator l) := fun l hl hd => by
    exact (witt_coordinate_difference (p := p) (K := PrimeLocalAnalysis.padic_matrix_set_transform p) (dep := finite_ball_iteration_bound ι κ φ n s) (n := n)
      (level_indices κ i) y l (m := n - 1) (by rw [hd]; omega)).ideal_morphism_transport (by simp [hl, hd])
  have h_mem_2362 : ∀ l, exists_residue_unit_generator l = ((pointed_extension_substitution (s := s) (k := k) n z ρ u (.inr (.inr (i, g))) l : ℤ) :
      WittVector p _) := fun l => map_intCast (WittVector.map _) _
  have h_loc_19504 : aeval (fun m => exists_residue_unit_generator (.inl m)) (ρ c) = exists_residue_unit_generator (.inr (.inl c)) := by
    rw [show (fun m => exists_residue_unit_generator (.inl m)) = integer_witt_lift p _ fun m =>
      pointed_extension_substitution (s := s) (k := k) n z ρ u (.inr (.inr (i, g))) (.inl m) from
      funext fun m => h_mem_2362 (.inl m), number_field_polynomial_property.aeval_integer_witt_lift, h_mem_2362]
    rfl
  have hsub := number_field_polynomial_property.witt_congruence_aeval_sub (witt_filtration_monotone_2 p (level_indices κ i) y)
    (by norm_num : (-1 : ℤ) ≤ 0) (c := fun m => exists_residue_unit_generator (.inl m))
    (u := fun m => exists_universal_support_polynomial p (finite_ball_iteration_bound ι κ φ n s) (PrimeLocalAnalysis.padic_matrix_set_transform p) (.inl m))
    (fun m => by rw [h_mem_2362]; exact number_field_polynomial_property.witt_coefficient_int_cast _)
    (fun m => hU (.inl m) (by simp [level_indices]) rfl) (ρ c)
  have he : finite_ball_atlas φ n s p ρ (true, c) = (aeval (fun m => exists_universal_support_polynomial p (finite_ball_iteration_bound ι κ φ n s)
      (PrimeLocalAnalysis.padic_matrix_set_transform p) (.inl m)) (ρ c) - aeval (fun m => exists_residue_unit_generator (.inl m)) (ρ c)) +
      -(exists_universal_support_polynomial p (finite_ball_iteration_bound ι κ φ n s) (PrimeLocalAnalysis.padic_matrix_set_transform p) (.inr (.inl c)) - exists_residue_unit_generator (.inr (.inl c))) := by
    rw [h_loc_19504]; simp only [finite_ball_atlas, ↓reduceIte]; ring
  rw [show -(weighted_monomial_index p n (signed_indices_1 κ) ⟨((true, c), j), hj⟩ : ℤ) = -1 * (p : ℤ) ^ j by
    simp [weighted_monomial_index, signed_indices_1, tagged_variable_weight], he]
  exact (hsub.add (hU _ (by simp [level_indices]) rfl).exi_106) j (by have : j < n := hj; omega)

variable (κ n) in
def polynomial_atlas_witt_coordinate_lift_1 : WittCoordinateLift p κ (Pol_101 (PrimeLocalAnalysis.padic_matrix_set_transform p) (tagged_variable_weight κ n)) := fun c =>
  exists_universal_support_polynomial p (tagged_variable_weight κ n) (PrimeLocalAnalysis.padic_matrix_set_transform p) (false, c) +
    exists_universal_support_polynomial p (tagged_variable_weight κ n) (PrimeLocalAnalysis.padic_matrix_set_transform p) (true, c)

theorem tagged_monomial_weight_eq (B : Mat_100 (fun _ : κ => n)) (a : Mat_100 (tagged_variable_weight κ n))
    (ha : a ∈ (ev (PrimeLocalAnalysis.padic_matrix_set_transform p) (fun _ : κ => n) (polynomial_atlas_witt_coordinate_lift_1 κ n p) (monomial B 1)).support) :
    Finsupp.weight (weighted_monomial_index p n (.univ : Finset (Bool × κ))) a =
      Finsupp.weight (weighted_monomial_index p n (.univ : Finset κ)) B := by
  apply le_antisymm
  · have h := eval_monomial_mem_weight_filtration (witt_coefficient_filtration p (tagged_variable_weight κ n) (PrimeLocalAnalysis.padic_matrix_set_transform p) n .univ)
      (MultivariatePolynomial_2.constant_mem_weight_zero_2 _) (fun v => (weighted_monomial_index p n .univ v : ℤ)) (polynomial_atlas_witt_coordinate_lift_1 κ n p) (fun v => by
        rw [show (weighted_monomial_index p n .univ v : ℤ) = 1 * (p : ℤ) ^ v.1.2 by simp [weighted_monomial_index]]
        exact ((universal_support_coeff_condition p (dep := tagged_variable_weight κ n) (false, v.1.1) rfl v.1.2).add
          (universal_support_coeff_condition p (dep := tagged_variable_weight κ n) (true, v.1.1) rfl v.1.2)) v.1.2 le_rfl) B
    have h2 := MultivariatePolynomial_2.mem_weight_filtration_iff_1.1 h a ha
    rw [MultivariatePolynomial_2.weight_int_cast, MultivariatePolynomial_2.weight_int_cast] at h2
    exact_mod_cast h2
  · have h := eval_monomial_mem_weight_filtration
      (MultivariatePolynomial_2.weighted_polynomial_filtration_1 (PrimeLocalAnalysis.padic_matrix_set_transform p) fun v : RelationTerm (tagged_variable_weight κ n) => -(weighted_monomial_index p n .univ v : ℤ))
      (MultivariatePolynomial_2.constant_mem_weight_zero_2 _) (fun v => -(weighted_monomial_index p n .univ v : ℤ)) (polynomial_atlas_witt_coordinate_lift_1 κ n p) (fun v => by
        rw [show -(weighted_monomial_index p n .univ v : ℤ) = -1 * (p : ℤ) ^ v.1.2 by simp [weighted_monomial_index]]
        exact ((universal_polynomial_weight_bound p (dep := tagged_variable_weight κ n) (false, v.1.1) rfl v.1.2).add
          (universal_polynomial_weight_bound p (dep := tagged_variable_weight κ n) (true, v.1.1) rfl v.1.2)) v.1.2 le_rfl) B
    have h2 := MultivariatePolynomial_2.mem_weight_filtration_iff_1.1 h a ha
    rw [weight_neg_monomial_index, weight_neg_monomial_index, neg_le_neg_iff] at h2
    exact_mod_cast h2

omit [Fintype ι] [Fintype κ] [Fintype φ] [DecidableEq κ] in
theorem witt_lift_monomial_eq_atlas_map (ρ : κ → MvPolynomial ι ℤ) (B : Mat_100 (fun _ : κ => n)) :
    ev (PrimeLocalAnalysis.padic_matrix_set_transform p) (tagged_variable_weight κ n) (finite_ball_atlas φ n s p ρ)
        (ev (PrimeLocalAnalysis.padic_matrix_set_transform p) (fun _ : κ => n) (polynomial_atlas_witt_coordinate_lift_1 κ n p) (monomial B 1)) =
      padic_atlas_map (κ := κ) (φ := φ) (s := s) p n (ev (PrimeLocalAnalysis.padic_matrix_set_transform p) (fun _ : κ => n)
        (fun c => aeval (exists_universal_support_polynomial p (fun _ : ι => n) (PrimeLocalAnalysis.padic_matrix_set_transform p)) (ρ c)) (monomial B 1)) := by
  simp only [ev]
  rw [MvPolynomial.comp_aeval_apply, MvPolynomial.comp_aeval_apply]
  refine congrArg (fun f => aeval f (monomial B 1)) (funext fun v => ?_)
  obtain ⟨⟨c, j⟩, hj⟩ := v
  have hj' : j < n := hj
  let σ : Pol_101 (PrimeLocalAnalysis.padic_matrix_set_transform p) (tagged_variable_weight κ n) →+* Pol_101 (PrimeLocalAnalysis.padic_matrix_set_transform p) (finite_ball_iteration_bound ι κ φ n s) :=
    (ev (PrimeLocalAnalysis.padic_matrix_set_transform p) (tagged_variable_weight κ n) (finite_ball_atlas φ n s p ρ)).toRingHom
  let ε : Pol_101 (PrimeLocalAnalysis.padic_matrix_set_transform p) (fun _ : ι => n) →+* Pol_101 (PrimeLocalAnalysis.padic_matrix_set_transform p) (finite_ball_iteration_bound ι κ φ n s) :=
    (padic_atlas_map (κ := κ) (φ := φ) (s := s) p n).toRingHom
  have hε : ∀ m, WittVector.map ε (exists_universal_support_polynomial p (fun _ : ι => n) (PrimeLocalAnalysis.padic_matrix_set_transform p) m) =
      exists_universal_support_polynomial p (finite_ball_iteration_bound ι κ φ n s) (PrimeLocalAnalysis.padic_matrix_set_transform p) (.inl m) := fun m => by
    refine WittVector.ext fun j => ?_
    by_cases hjm : j < n
    · rw [WittVector.map_coeff, relation_coeff_eq_variable_1 p (dep := fun _ : ι => n) m hjm,
        relation_coeff_eq_variable_1 p (dep := finite_ball_iteration_bound ι κ φ n s) (.inl m) hjm]
      exact rename_X _ _
    · simp [exists_universal_support_polynomial, hjm, ε, padic_atlas_map, finite_ball_iteration_bound]
  have trace_bound_of_entry_bounds : WittVector.truncate n (WittVector.map σ (polynomial_atlas_witt_coordinate_lift_1 κ n p c)) =
      WittVector.truncate n
        (WittVector.map ε (aeval (exists_universal_support_polynomial p (fun _ : ι => n) (PrimeLocalAnalysis.padic_matrix_set_transform p)) (ρ c))) := by
    have hb : ∀ b : Bool, WittVector.truncate n
        (WittVector.map σ (exists_universal_support_polynomial p (tagged_variable_weight κ n) (PrimeLocalAnalysis.padic_matrix_set_transform p) (b, c))) =
        WittVector.truncate n (finite_ball_atlas φ n s p ρ (b, c)) := fun b =>
      truncate_eval_universal_witt (dep := tagged_variable_weight κ n) (finite_ball_atlas φ n s p ρ) (b, c)
    rw [number_field_polynomial_property.map_aeval_int, funext hε, polynomial_atlas_witt_coordinate_lift_1, map_add, map_add, hb, hb, ← map_add]
    congr 1
    simp [finite_ball_atlas]
  have h := congrArg (TruncatedWittVector.coeff ⟨j, hj'⟩) trace_bound_of_entry_bounds
  rwa [WittVector.coeff_truncate, WittVector.coeff_truncate, WittVector.map_coeff,
    WittVector.map_coeff] at h

theorem mapped_monomial_mem_weight_filtration (hn : 0 < n) {k : ℕ} (hk : 1 ≤ k)
    (ρ : κ → MvPolynomial ι ℤ) (hρ : ∀ c, (ρ c).totalDegree ≤ k) (a : Mat_100 (tagged_variable_weight κ n)) :
    ev (PrimeLocalAnalysis.padic_matrix_set_transform p) (tagged_variable_weight κ n) (finite_ball_atlas φ n s p ρ) (monomial a 1) ∈
      weight_filtration_1 p (finite_ball_iteration_bound ι κ φ n s) (PrimeLocalAnalysis.padic_matrix_set_transform p) (coeff_eq_zero_of_deriv_eq_one_of_sum_eq_zero .univ) (k * finrank_adjoin_le_card_of_galois_labels p (coeff_eq_zero_of_deriv_eq_one_of_sum_eq_zero .univ) a) := by
  have hm : Monotone (witt_coefficient_filtration p (finite_ball_iteration_bound ι κ φ n s) (PrimeLocalAnalysis.padic_matrix_set_transform p) n .univ).F :=
    MultivariatePolynomial_2.monotone_weight_filtration _
  have hw : ∀ l : PrimeFamilyCompatibility ι κ φ s, finite_ball_iteration_bound ι κ φ n s l = n → ∀ m, MultivariatePolynomial_2.witt_coefficient_condition
      (witt_coefficient_filtration p _ (PrimeLocalAnalysis.padic_matrix_set_transform p) n .univ) 1 m (exists_universal_support_polynomial p _ (PrimeLocalAnalysis.padic_matrix_set_transform p) l) :=
    fun l hl m => universal_support_coeff_condition p l hl m
  have hsplit : ∀ eval_eq_zero_of_aeval_eq_zero_of_indep m, MultivariatePolynomial_2.witt_coefficient_condition (witt_coefficient_filtration p _ (PrimeLocalAnalysis.padic_matrix_set_transform p) n .univ) k m
      (finite_ball_atlas φ n s p ρ eval_eq_zero_of_aeval_eq_zero_of_indep) := fun ⟨b, c⟩ m => by
    have hy := (hw (.inr (.inl c)) rfl m).mono hm (by exact_mod_cast hk : (1 : ℤ) ≤ k)
    cases b
    · exact hy
    · have hr := number_field_polynomial_property.witt_coefficient_condition_aeval hm zero_le_one (fun l => hw (.inl l) rfl m) (hρ c)
      change MultivariatePolynomial_2.witt_coefficient_condition _ _ _ (_ - _)
      rw [sub_eq_add_neg]
      exact (hr.ideal_morphism_transport (by ring)).add hy.exi_106
  have h := eval_monomial_mem_weight_filtration (witt_coefficient_filtration p (finite_ball_iteration_bound ι κ φ n s) (PrimeLocalAnalysis.padic_matrix_set_transform p) n .univ)
    (MultivariatePolynomial_2.constant_mem_weight_zero_2 _)
    (fun v => (k : ℤ) * (weighted_monomial_index p n .univ v : ℤ)) (finite_ball_atlas φ n s p ρ) (fun v => by
      rw [show (k : ℤ) * (weighted_monomial_index p n .univ v : ℤ) = k * (p : ℤ) ^ v.1.2 by simp [weighted_monomial_index, tagged_variable_weight]]
      exact hsplit v.1.1 v.1.2 v.1.2 le_rfl) a
  rw [weight_integer_scale] at h
  refine mem_iff_support_weight_le.2 fun b hb => ?_
  have h2 := MultivariatePolynomial_2.mem_weight_filtration_iff_1.1 h b hb
  rw [MultivariatePolynomial_2.weight_int_cast] at h2
  rw [weighted_exponent_sum (finite_ball_iteration_bound_le hn), weighted_exponent_sum (dep := tagged_variable_weight κ n) (fun _ => le_rfl),
    ← mul_assoc]
  gcongr
  exact_mod_cast h2

theorem adjoint_span_weight_estimate_1 (hn : 0 < n) (ρ : κ → MvPolynomial ι ℤ)
    (a : Mat_100 (tagged_variable_weight κ n)) :
    ev (PrimeLocalAnalysis.padic_matrix_set_transform p) (tagged_variable_weight κ n) (finite_ball_atlas φ n s p ρ) (monomial a 1) ∈
      weighted_polynomial_submodule_1 p (finite_ball_iteration_bound ι κ φ n s) (PrimeLocalAnalysis.padic_matrix_set_transform p) (coeff_eq_zero_of_deriv_eq_one_of_sum_eq_zero (compatible_prime_families κ))
        (finrank_adjoin_le_card_of_galois_labels p (coeff_eq_zero_of_deriv_eq_one_of_sum_eq_zero (signed_index_set κ)) a) := by
  have h := eval_monomial_mem_weight_filtration (K := PrimeLocalAnalysis.padic_matrix_set_transform p) _
    (MultivariatePolynomial_2.constant_mem_weight_zero_2 _)
    _ (finite_ball_atlas φ n s p ρ) (neg_weighted_monomial_bound p ρ) a
  rw [weight_neg_monomial_index] at h
  rw [weighted_exponent_sum (dep := tagged_variable_weight κ n) (fun _ => le_rfl)]
  exact filtration_rescale_bound (finite_ball_iteration_bound_le hn) _ h

theorem iteration_filtration_bound (hn : 0 < n) {k : ℕ} (z : ι → ℤ)
    (ρ : κ → MvPolynomial ι ℤ) (u : ℕ → φ → MvPolynomial ι ℤ) (i : Fin s)
    (g : ι → Fin (finite_type_polynomial_complexity_bound ι n s k + 1)) (a : Mat_100 (tagged_variable_weight κ n)) :
    trdeg_of_independent_coordinate_polynomials (finite_ball_iteration_bound ι κ φ n s) (PrimeLocalAnalysis.padic_matrix_set_transform p)
             (integer_witt_lift p _ (pointed_extension_substitution (s := s) (k := k) n z ρ u (.inr (.inr (i, g)))))
             (ev (PrimeLocalAnalysis.padic_matrix_set_transform p) (tagged_variable_weight κ n) (finite_ball_atlas φ n s p ρ) (monomial a 1)) ∈
      weighted_polynomial_submodule_1 p (finite_ball_iteration_bound ι κ φ n s) (PrimeLocalAnalysis.padic_matrix_set_transform p) (coeff_eq_zero_of_deriv_eq_one_of_sum_eq_zero (level_indices κ i))
        (finrank_adjoin_le_card_of_galois_labels p (coeff_eq_zero_of_deriv_eq_one_of_sum_eq_zero (signed_indices_1 κ)) a) := by
  have h := eval_monomial_mem_weight_filtration (K := PrimeLocalAnalysis.padic_matrix_set_transform p) _ (fun _ => filtration_zero_inclusion p _ _ _) _
    (finite_ball_atlas φ n s p ρ)
    (indexed_coeff_mem_witt_filtration p hn z ρ u i g) a
  rw [weight_neg_monomial_index] at h
  rw [weighted_exponent_sum (dep := tagged_variable_weight κ n) (fun _ => le_rfl)]
  exact filtration_rescale_bound (finite_ball_iteration_bound_le hn) _ (AddSubgroup.mem_comap.1 h)

end split

private theorem mem_polynomial_space_of_mem (p : ℕ) [Fact p.Prime] {τ V : Type} [DecidableEq τ]
    (dep : τ → ℕ) (N : ℝ) (y : V → τ → ℤ) (x₀ : BoundedLatticePairs (w_arith.SevenIndexConstraint τ V)) (l : List (BoundedLatticePairs (w_arith.SevenIndexConstraint τ
        V)))
    {q : uniform_projective_property p dep (PrimeLocalAnalysis.padic_matrix_set_transform p) N} (h₀ : q ∈ w_arith.ConstantTuple_1.dual_lattice_submodule p dep N y x₀)
    (h : ∀ x ∈ l, q ∈ w_arith.ConstantTuple_1.dual_lattice_submodule p dep N y x) :
    q ∈ w_arith.ConstantTuple_1.dual_lattice_submodule p dep N y (BoundedLatticePairs.fold_lattice_pairs x₀ l) := by
  induction l with
  | nil => exact h₀
  | cons x l ih =>
    change q ∈ w_arith.ConstantTuple_1.dual_lattice_submodule p dep N y x ⊓ w_arith.ConstantTuple_1.dual_lattice_submodule p dep N y (BoundedLatticePairs.fold_lattice_pairs x₀ l)
    exact Submodule.mem_inf.2 ⟨h x List.mem_cons_self, ih fun x' hx' => h x' (.tail _ hx')⟩

theorem map_mul_eq_filtered_support_sum {τ K S : Type} [CommRing K] [CommRing S] [Algebra K S]
    (σ : MvPolynomial τ K →ₐ[K] S) (G : MvPolynomial τ K) (A : S) (P : (τ →₀ ℕ) → Prop)
    [DecidablePred P] :
    σ G * A = ∑ a ∈ G.support.filter (fun a => ¬ P a), G.coeff a • σ (monomial a 1) * A +
      ∑ a ∈ G.support.filter P, G.coeff a • σ (monomial a 1) * A := by
  rw [add_comm, Finset.sum_filter_add_sum_filter_not]
  conv_lhs => rw [G.as_sum]
  rw [map_sum, Finset.sum_mul]
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [← map_smul, smul_monomial, smul_eq_mul, mul_one]

theorem polynomial_support_criterion : padic_atlas_monomial_condition := by
  intro hmono ι κ φ _ _ _ n s k _ _ _ hn hnk _ z ρ u p _ N y' hρ hcong i B A ana_102 hB hA hBN
  classical
  have hk : 1 ≤ k := hn.trans_le hnk
  have hω : ∀ (T : Finset (PrimeFamilyCompatibility ι κ φ s)) l, 0 ≤ coeff_eq_zero_of_deriv_eq_one_of_sum_eq_zero T l := fun T l => by
    unfold coeff_eq_zero_of_deriv_eq_one_of_sum_eq_zero; split_ifs <;> norm_num
  have orbit_height : ∀ v l, pointed_extension_substitution (s := s) (k := k) n z ρ u v l ≡ y' v l
      [ZMOD (p : ℤ) ^ finite_ball_iteration_bound ι κ φ n s l] := fun v l =>
    (hcong v l).symm.of_dvd (pow_dvd_pow _ (finite_ball_iteration_bound_le hn l))
  rw [← witt_lift_monomial_eq_atlas_map p ρ B,
    map_mul_eq_filtered_support_sum _ _ A (fun a => real_place_factor_1 k s * N < finrank_adjoin_le_card_of_galois_labels p (coeff_eq_zero_of_deriv_eq_one_of_sum_eq_zero (signed_index_set κ)) a)]
  set G := ev (PrimeLocalAnalysis.padic_matrix_set_transform p) (fun _ : κ => n) (polynomial_atlas_witt_coordinate_lift_1 κ n p) (monomial B 1)
  set σ := ev (PrimeLocalAnalysis.padic_matrix_set_transform p) (tagged_variable_weight κ n) (finite_ball_atlas φ n s p ρ)
  have exists_weighted_homogeneous_monic_relation : ∀ a ∈ G.support, finrank_adjoin_le_card_of_galois_labels p (coeff_eq_zero_of_deriv_eq_one_of_sum_eq_zero .univ) a = finrank_adjoin_le_card_of_galois_labels p 1 B := fun a ha => by
    rw [show (1 : κ → ℝ) = coeff_eq_zero_of_deriv_eq_one_of_sum_eq_zero .univ from funext fun l => by simp [coeff_eq_zero_of_deriv_eq_one_of_sum_eq_zero],
      weighted_exponent_sum (dep := tagged_variable_weight κ n) (fun _ => le_rfl),
      weighted_exponent_sum (dep := fun _ : κ => n) (fun _ => le_rfl),
      tagged_monomial_weight_eq p B a ha]
  have h_loc_22810 : ∀ S ⊆ G.support, ∑ a ∈ S, G.coeff a • σ (monomial a 1) * A ∈
      uniform_projective_property p (finite_ball_iteration_bound ι κ φ n s) (PrimeLocalAnalysis.padic_matrix_set_transform p) N := fun S hS =>
    Submodule.sum_mem _ fun a ha => by
      have h1 := mapped_monomial_mem_weight_filtration (φ := φ) (s := s) p hn hk ρ hρ a
      rw [exists_weighted_homogeneous_monic_relation a (hS ha), show (coeff_eq_zero_of_deriv_eq_one_of_sum_eq_zero .univ : PrimeFamilyCompatibility ι κ φ s → ℝ) = 1 from
        funext fun l => by simp [coeff_eq_zero_of_deriv_eq_one_of_sum_eq_zero]] at h1
      have h2 := mul_mem_weight_filtration_add_2 (Submodule.smul_mem _ (G.coeff a) h1) hA
      exact mem_weighted_submodule_iff_support.2 fun b hb => (mem_iff_support_weight_le.1 h2 b hb).trans_lt hBN
  have hY : ∑ a ∈ G.support.filter (fun a => real_place_factor_1 k s * N < finrank_adjoin_le_card_of_galois_labels p (coeff_eq_zero_of_deriv_eq_one_of_sum_eq_zero (signed_index_set κ)) a),
      G.coeff a • σ (monomial a 1) * A ∈
        weight_filtration_submodule (finite_ball_iteration_bound ι κ φ n s) (PrimeLocalAnalysis.padic_matrix_set_transform p) (integer_witt_lift p _ (y' (.inl ())))
          (coeff_eq_zero_of_deriv_eq_one_of_sum_eq_zero (compatible_prime_families κ)) (real_place_factor_1 k s * N) := by
    refine hmono p _ (pointed_extension_substitution (s := s) (k := k) n z ρ u (.inl ())) _ _ _ _
      (fun l _ => orbit_height _ l) subset_rfl ?_
    rw [show integer_witt_lift p (PrimeLocalAnalysis.padic_matrix_set_transform p) (pointed_extension_substitution (s := s) (k := k) n z ρ u (.inl ())) = 0 from
      funext fun l => by simp [integer_witt_lift, pointed_extension_substitution], zero_lift_eq_weighted_space]
    refine Submodule.sum_mem _ fun a ha => ?_
    have h1 : σ (monomial a 1) ∈ weighted_polynomial_space p (finite_ball_iteration_bound ι κ φ n s) (PrimeLocalAnalysis.padic_matrix_set_transform p)
        (coeff_eq_zero_of_deriv_eq_one_of_sum_eq_zero (compatible_prime_families κ)) (real_place_factor_1 k s * N) :=
      mem_weight_submodule_iff.2 fun b hb => (Finset.mem_filter.1 ha).2.trans_le
        (mem_filtration_iff_support.1 (adjoint_span_weight_estimate_1 (φ := φ) (s := s) p hn ρ a) b hb)
    have h2 := mul_mem_weighted_polynomial_space h1 (mem_filtration_iff_support.2 fun b _ => degree_nonneg_of_effective (hω _) b : A ∈ weighted_polynomial_submodule_1 p _ _ _ 0)
    rw [add_zero] at h2
    rw [smul_mul_assoc]; exact Submodule.smul_mem _ _ h2
  have h_lt_654 : ∀ g : ι → Fin (finite_type_polynomial_complexity_bound ι n s k + 1),
      ∑ a ∈ G.support.filter (fun a => ¬ real_place_factor_1 k s * N < finrank_adjoin_le_card_of_galois_labels p (coeff_eq_zero_of_deriv_eq_one_of_sum_eq_zero (signed_index_set κ)) a),
        G.coeff a • σ (monomial a 1) * A ∈
        weight_filtration_submodule (finite_ball_iteration_bound ι κ φ n s) (PrimeLocalAnalysis.padic_matrix_set_transform p) (integer_witt_lift p _ (y' (.inr (.inr (i, g)))))
          (coeff_eq_zero_of_deriv_eq_one_of_sum_eq_zero (level_indices κ i)) (2 * real_place_factor_1 k s * N) := fun g => by
    refine hmono p _ (pointed_extension_substitution (s := s) (k := k) n z ρ u (.inr (.inr (i, g)))) _ _ _ _
      (fun l _ => orbit_height _ l) subset_rfl (Submodule.sum_mem _ fun a ha => ?_)
    obtain ⟨harnack_imaginary_part, polynomial_differentiation⟩ := Finset.mem_filter.1 ha
    have hsplit : finrank_adjoin_le_card_of_galois_labels p (coeff_eq_zero_of_deriv_eq_one_of_sum_eq_zero .univ) a =
        finrank_adjoin_le_card_of_galois_labels p (coeff_eq_zero_of_deriv_eq_one_of_sum_eq_zero (signed_index_set κ)) a + finrank_adjoin_le_card_of_galois_labels p (coeff_eq_zero_of_deriv_eq_one_of_sum_eq_zero (signed_indices_1 κ)) a := by
      rw [← weight_add_1]; congr 1; funext ⟨b, c⟩
      cases b <;> simp [coeff_eq_zero_of_deriv_eq_one_of_sum_eq_zero, signed_index_set, signed_indices_1]
    have hE : 2 * real_place_factor_1 k s * N < finrank_adjoin_le_card_of_galois_labels p (coeff_eq_zero_of_deriv_eq_one_of_sum_eq_zero (signed_indices_1 κ)) a := by
      have := exists_weighted_homogeneous_monic_relation a harnack_imaginary_part; have := not_lt.1 polynomial_differentiation; linarith
    have h1 : σ (monomial a 1) ∈ weight_filtration_submodule (finite_ball_iteration_bound ι κ φ n s) (PrimeLocalAnalysis.padic_matrix_set_transform p)
        (integer_witt_lift p _ (pointed_extension_substitution (s := s) (k := k) n z ρ u (.inr (.inr (i, g)))))
        (coeff_eq_zero_of_deriv_eq_one_of_sum_eq_zero (level_indices κ i)) (2 * real_place_factor_1 k s * N) :=
      Submodule.mem_comap.2 (mem_weight_submodule_iff.2 fun b hb =>
        hE.trans_le (mem_filtration_iff_support.1 (iteration_filtration_bound p hn z ρ u i g a) b hb))
    rw [smul_mul_assoc]; exact Submodule.smul_mem _ _ (mul_mem_weight_filtration_of_left_mem (hω _) h1 A)
  refine ⟨add_mem (h_loc_22810 _ (Finset.filter_subset _ _)) (h_loc_22810 _ (Finset.filter_subset _ _)), ?_⟩
  change _ ∈ w_arith.ConstantTuple_1.dual_lattice_submodule p (finite_ball_iteration_bound ι κ φ n s) N y' (coordinate_lattice_pairs κ n i) ⊔
    w_arith.ConstantTuple_1.dual_lattice_submodule p (finite_ball_iteration_bound ι κ φ n s) N y' (bounded_parameter_pairs κ n)
  refine Submodule.mem_sup.2
    ⟨⟨_, h_loc_22810 _ (Finset.filter_subset _ _)⟩, ?_, ⟨_, h_loc_22810 _ (Finset.filter_subset _ _)⟩, hY, rfl⟩
  refine mem_polynomial_space_of_mem p _ N y' _ _ (h_lt_654 _) fun x hx => ?_
  obtain ⟨g, -, rfl⟩ := List.mem_map.1 hx
  exact h_lt_654 g

end ExplicitBounds_1.ArithmeticGrowth
