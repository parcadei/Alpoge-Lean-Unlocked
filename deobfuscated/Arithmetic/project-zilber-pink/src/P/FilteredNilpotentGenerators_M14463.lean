module
public import P.ExistsBoundedMonomialRepresentation_M39887
public import P.LocalMatrixAlgebraData_M59360

@[expose] public section

noncomputable section
namespace Ari_102.Pri_101.PolynomialElimination_2.PolynomialExponents
open MvPolynomial

variable {p : ℕ} [Fact p.Prime] {ι : Type} [Fintype ι] [DecidableEq ι] {dep : ι → ℕ} {c : ℕ → ℕ}
  {K A : Type} [Field K] [CharP K p] [CommRing A] [Algebra K A]

variable (p) in
structure FilteredNilpotentGenerators (F : Inv_100 K A (RelationTerm dep → ℕ)) (D : ℕ) (n : RelationTerm dep → ℕ → A) : Prop where
  mem : ∀ β i, n β i ∈ F.G (· = Pi.single β (p ^ i))
  nil : ∀ β i, n β i ^ p ^ (β.1.2 + 1) = 0
  cut : ∀ β : RelationTerm dep, ∀ x ∈ F.G fun w => p ^ (D + β.1.2 + 1) ≤ w β, x = 0

omit [Fact p.Prime] in
theorem char_cast_eq_zero (K : Type) [Field K] [CharP K p] {A : Type} [CommRing A] [Algebra K A] :
    (p : A) = 0 :=
  (map_natCast (algebraMap K A) p).symm.trans (by rw [CharP.cast_eq_zero, map_zero])

variable {F : Inv_100 K A (RelationTerm dep → ℕ)} {D : ℕ} {n : RelationTerm dep → ℕ → A}

omit [Fact p.Prime] [Fintype ι] [CharP K p] in
theorem FilteredNilpotentGenerators.pow_mem_witt_evaluation_submodule (h : FilteredNilpotentGenerators p F D n) (β : RelationTerm dep) (i s : ℕ) :
    n β i ^ s ∈ F.G (· = Pi.single β (s * p ^ i)) :=
  F.mono (fun _ hw => hw.trans (by rw [← Pi.single_smul, smul_eq_mul]))
    (F.pow_mem_witt_evaluation_submodule additive_relation_eq (h.mem β i) s)

omit [Fintype ι] [CharP K p] in
theorem FilteredNilpotentGenerators.generator_pow_prime_pow_eq_zero (h : FilteredNilpotentGenerators p F D n) (β : RelationTerm dep) {i k : ℕ} (hi : D + β.1.2 + 1 ≤ k + i) :
    n β i ^ p ^ k = 0 :=
  h.cut β _ <| F.mono (fun w hw => by
    rw [hw, Pi.single_eq_same, ← pow_add]
    exact Nat.pow_le_pow_right (Fact.out : p.Prime).pos hi) (h.pow_mem_witt_evaluation_submodule β i _)

variable (p c) in
def place_interpolation_coeff (D : ℕ) (n : RelationTerm dep → ℕ → A) (β : RelationTerm dep) (z : ℤ) : A :=
  ∏ i ∈ Finset.range D, witt_coordinate_eval_1 c (β.1.2 + 1) ((-z : ℤ) : WittVector p A) (n β i)

omit [Fintype ι] [CharP K p] in
theorem FilteredNilpotentGenerators.interpolation_coeff_mem_filtration (h : FilteredNilpotentGenerators p F D n) (hc : WittExponentialCoefficients p c) (β : RelationTerm dep) (z : ℤ) :
    place_interpolation_coeff p c D n β z ∈ F.G fun w => w β ≤ 2 * p ^ (D + β.1.2) ∧ ∀ β' ≠ β, w β' = 0 := by
  have hR : AdditiveRelation fun (m : ℕ) (w : RelationTerm dep → ℕ) => w β ≤ m ∧ ∀ β' ≠ β, w β' = 0 :=
    ⟨⟨le_rfl, fun _ _ => rfl⟩, fun _ _ _ _ h₁ h₂ => ⟨Nat.add_le_add h₁.1 h₂.1, fun β' hβ' => by
      simp [h₁.2 β' hβ', h₂.2 β' hβ']⟩⟩
  refine F.mono (fun w hw => ⟨hw.1.trans (sum_prime_powers_le_1 D β.1.2), hw.2⟩)
    (F.prod_mem_both_filtrations hR _ fun i _ => ?_)
  refine witt_coordinate_eval_integer_mem hc.zero (fun s => ?_) _ _
  rcases lt_or_ge s (p ^ (β.1.2 + 1)) with hs | hs
  · refine F.mono (fun w hw => ?_) (h.pow_mem_witt_evaluation_submodule β i s)
    subst hw
    exact ⟨by rw [Pi.single_eq_same]; exact Nat.mul_le_mul_right _ hs.le,
      fun β' hβ' => Pi.single_eq_of_ne hβ' _⟩
  · rw [pow_eq_zero_of_le hs (h.nil β i)]; exact zero_mem _

omit [Fintype ι] in
theorem FilteredNilpotentGenerators.interpolation_coeff_mul_prod (h : FilteredNilpotentGenerators p F D n) (hc : WittExponentialCoefficients p c) (β : RelationTerm dep) (z : ℤ) {M : ℕ}
    (hM : D + β.1.2 + 1 ≤ M) :
    (∏ i ∈ Finset.range M, witt_coordinate_eval_1 c (β.1.2 + 1) (z : WittVector p A) (n β i)) * place_interpolation_coeff p c D n β z =
      ∏ k ∈ Finset.range (β.1.2 + 1), witt_coordinate_eval_1 c (β.1.2 + 1) (z : WittVector p A) (n β (D + k)) := by
  have hinv : (∏ i ∈ Finset.range D, witt_coordinate_eval_1 c (β.1.2 + 1) (z : WittVector p A) (n β i)) *
      place_interpolation_coeff p c D n β z = 1 := by
    rw [place_interpolation_coeff, ← Finset.prod_mul_distrib]
    exact Finset.prod_eq_one fun i _ => by
      rw [Int.cast_neg]; exact witt_eval_mul_neg hc (char_cast_eq_zero K) (h.nil β i) _
  rw [← Finset.prod_subset (Finset.range_mono (by omega : D + (β.1.2 + 1) ≤ M)) fun i _ hi => ?_,
    Finset.prod_range_add, mul_right_comm, hinv, one_mul]
  rw [Finset.mem_range, not_lt] at hi
  have h0 : n β i = 0 := by simpa using h.generator_pow_prime_pow_eq_zero β (i := i) (k := 0) (by omega)
  rw [h0, witt_coordinate_eval_zero hc.zero]

omit [Fintype ι] in
theorem FilteredNilpotentGenerators.witt_coordinate_prime_pow_eval (h : FilteredNilpotentGenerators p F D n) (hc : WittExponentialCoefficients p c) (β : RelationTerm dep) :
    ∃ f : Polynomial K, f.coeff 0 = 1 ∧ ∏ k ∈ Finset.range (β.1.2 + 1),
      witt_coordinate_eval_1 c (β.1.2 + 1) (((p : ℤ) ^ β.1.2 : ℤ) : WittVector p A) (n β (D + k)) =
        Polynomial.aeval (n β D ^ p ^ β.1.2) f := by
  refine ⟨∑ i ∈ Finset.range (p ^ (β.1.2 + 1)), Polynomial.C (c i : K) * Polynomial.X ^ i, ?_, ?_⟩
  · rw [Polynomial.coeff_zero_eq_eval_zero]
    simpa [Polynomial.eval_finsetSum] using
      weighted_sum_dvd_triples_le (S := K) hc.zero (prime_pow_ne_zero_1 (p := p) (β.1.2 + 1))
  rw [Finset.prod_eq_single_of_mem 0 (by simp) fun k _ hk => ?_,
    witt_coordinate_eval_prime_pow K hc.zero (Nat.lt_succ_self _)]
  · simp
  rw [witt_coordinate_eval_prime_pow K hc.zero (Nat.lt_succ_self _),
    h.generator_pow_prime_pow_eq_zero β (i := D + k) (k := β.1.2) (by omega)]
  exact weighted_sum_dvd_triples_le hc.zero (prime_pow_ne_zero_1 _)

variable (p) in
def shift (D : ℕ) : Mat_100 dep →+ (RelationTerm dep → ℕ) where
  toFun s β := p ^ D * s β
  map_zero' := funext fun _ => by simp
  map_add' s s' := funext fun _ => by simp [mul_add]

variable (dep) in
def encard_bounded_polynomial_pairs_le : Finset (Σ _ : RelationTerm dep, ℕ) := Finset.univ.sigma fun β => Finset.range (β.1.2 + 1)

omit [DecidableEq ι] in
theorem lift_mem_iff_polynomial_bound {a : Σ _ : RelationTerm dep, ℕ} : a ∈ encard_bounded_polynomial_pairs_le dep ↔ a.2 ≤ a.1.1.2 := by
  rw [encard_bounded_polynomial_pairs_le, Finset.mem_sigma, Finset.mem_range, Nat.lt_add_one_iff]
  exact and_iff_right (Finset.mem_univ _)

variable (p c) in
def exists_galois_equivariant_injection (D : ℕ) (n : RelationTerm dep → ℕ → A) : Pol_101 A dep :=
  ∏ a ∈ encard_bounded_polynomial_pairs_le dep, factorial_mem_prime_of_log_norm_bound p dep c a.1.1.1 (dep a.1.1.1 - 1 - a.2) (n a.1 (D + (a.1.1.2 - a.2)))

omit [Fact p.Prime] [Fintype ι] [CharP K p] in
theorem FilteredNilpotentGenerators.mem_shifted_weight_space (h : FilteredNilpotentGenerators p F D n) (β : RelationTerm dep) (e : ℕ) :
    n β (D + e) ∈ (F.exi_108 (shift p D)).G (· = Finsupp.single β (p ^ e)) := by
  refine F.mono (fun w hw => ⟨_, rfl, hw.trans (funext fun γ => ?_)⟩) (h.mem β (D + e))
  by_cases hγ : γ = β <;> simp [shift, hγ, pow_add]

omit [Fintype ι] [CharP K p] in
theorem FilteredNilpotentGenerators.shift_mem_weighted_filtration (h : FilteredNilpotentGenerators p F D n) (β : RelationTerm dep) {k : ℕ} (hk : k ≤ β.1.2) :
    n β (D + (β.1.2 - k)) ∈
      (F.exi_108 (shift p D)).G (weighted_tuple_condition p (Pi.single β.1.1 (p ^ (dep β.1.1 - 1 - k)))) :=
  (F.exi_108 _).mono (fun _ hs => by rw [hs]; exact prime_power_single_condition β hk) (h.mem_shifted_weight_space β _)

omit [Fintype ι] [CharP K p] in
theorem FilteredNilpotentGenerators.nil' (h : FilteredNilpotentGenerators p F D n) (β : RelationTerm dep) (i : ℕ) : n β i ^ p ^ dep β.1.1 = 0 :=
  pow_eq_zero_of_le (Nat.pow_le_pow_right (Fact.out : p.Prime).pos β.2) (h.nil β i)

theorem FilteredNilpotentGenerators.witt_character_of_exponential_coefficients (h : FilteredNilpotentGenerators p F D n) (hc : WittExponentialCoefficients p c) : WittCharacter p (exists_galois_equivariant_injection p c D n) :=
  witt_character_prod _ fun a _ => witt_character_of_nilpotent hc (char_cast_eq_zero K) _ _ (h.nil' a.1 _)

theorem FilteredNilpotentGenerators.witt_character_filtration_bound (h : FilteredNilpotentGenerators p F D n) (u : ι → ℕ) :
    weighted_polynomial_span p K (exists_galois_equivariant_injection p c D n) u ≤ (F.exi_108 (shift p D)).G (weighted_tuple_condition p u) := by
  have hg : (F.exi_108 (shift p D)).GradedWittAction (fun I => weighted_tuple_condition p (exists_ring_maps_with_nilpotent_images p I)) (exists_galois_equivariant_injection p c D n) :=
    Inv_100.GradedWittAction.witt_filtration_finset_prod (weighted_refinement_bound weighted_tuple_additive_relation) _
      fun a ha => factorial_valuation_estimate (char_cast_eq_zero K) weighted_tuple_additive_relation (h.shift_mem_weighted_filtration a.1 (lift_mem_iff_polynomial_bound.1 ha))
  rw [weighted_polynomial_span, Submodule.span_le]
  rintro _ ⟨I, rfl, rfl⟩
  exact hg I

theorem FilteredNilpotentGenerators.witt_coordinate_sum_expansion (h : FilteredNilpotentGenerators p F D n) (hc : WittExponentialCoefficients p c) (z : ι → ℤ) :
    ev A dep (integer_witt_lift p A z) (exists_galois_equivariant_injection p c D n) =
      ∏ β : RelationTerm dep, ∏ k ∈ Finset.range (β.1.2 + 1),
        witt_coordinate_eval_1 c (β.1.2 + 1) (z β.1.1 : WittVector p A) (n β (D + k)) := by
  rw [exists_galois_equivariant_injection, map_prod, encard_bounded_polynomial_pairs_le, Finset.prod_sigma]
  refine Finset.prod_congr rfl fun β _ => ?_
  rw [← Finset.prod_range_reflect
    (fun k => witt_coordinate_eval_1 c (β.1.2 + 1) (z β.1.1 : WittVector p A) (n β (D + k)))]
  refine Finset.prod_congr rfl fun k _ => ?_
  rw [eval_witt_character (char_cast_eq_zero K), witt_eval_stable_of_nilpotent hc.zero β.2 _ (h.nil β _), Nat.add_sub_cancel]

theorem FilteredNilpotentGenerators.witt_shift_difference_mem_filtration (h : FilteredNilpotentGenerators p F D n) (hc : WittExponentialCoefficients p c) (β : RelationTerm dep) (hl : 0 < dep β.1.1) :
    (exists_galois_equivariant_injection p c D n).coeff (Finsupp.single (exists_bounded_monomial_representation β.1.1 0 hl) (p ^ (dep β.1.1 - 1 - β.1.2))) - n β D ∈
      (F.exi_108 (shift p D)).G (adjoint_span_degree_condition p (Pi.single β.1.1 (p ^ (dep β.1.1 - 1 - β.1.2)))) := by
  have hm : (⟨β, β.1.2⟩ : Σ _ : RelationTerm dep, ℕ) ∈ encard_bounded_polynomial_pairs_le dep := lift_mem_iff_polynomial_bound.2 le_rfl
  have key : (exists_galois_equivariant_injection p c D n).coeff _ - _ ∈ _ :=
    prod_mem_weighted_filtration hc (char_cast_eq_zero K) weighted_tuple_additive_relation weighted_tuple_add (encard_bounded_polynomial_pairs_le dep) (L := fun a => a.1.1.1)
      (e := fun a => dep a.1.1.1 - 1 - a.2) (ν := fun a => n a.1 (D + (a.1.1.2 - a.2)))
      (fun a ha => h.shift_mem_weighted_filtration a.1 (lift_mem_iff_polynomial_bound.1 ha)) (fun a _ => h.nil' a.1 _) hl
      (dep β.1.1 - 1 - β.1.2)
  rw [← Finset.add_sum_erase _ _ hm, ← sub_sub] at key
  have := (Submodule.sub_mem_iff_left _ (Submodule.sum_mem _ ?_)).1 key
  · convert this using 3; simp
  rintro ⟨γ, k⟩ ha
  obtain ⟨eva_108, hk⟩ := Finset.mem_erase.1 ha
  have hk : k ≤ γ.1.2 := lift_mem_iff_polynomial_bound.1 hk
  dsimp only
  split_ifs with h_loc_1271
  · obtain ⟨hl', he⟩ : γ.1.1 = β.1.1 ∧ dep γ.1.1 - 1 - k = dep β.1.1 - 1 - β.1.2 := h_loc_1271
    have hkj : k = β.1.2 := by have := γ.2; have := β.2; have := congrArg dep hl'; omega
    have hpos : γ.1.2 - k ≠ 0 := fun h0 => eva_108 (by
      obtain rfl : γ = β := Subtype.ext (Prod.ext hl' (by omega))
      rw [hkj])
    refine (F.exi_108 _).mono (fun s hs => ?_) (h.mem_shifted_weight_space γ _)
    rw [hs, adjoint_span_degree_condition, Finsupp.degree_single, ← he, ← hl']
    exact ⟨prime_power_single_condition γ hk, Nat.one_lt_pow hpos (Fact.out : p.Prime).one_lt⟩
  · exact zero_mem _

end Ari_102.Pri_101.PolynomialElimination_2.PolynomialExponents
