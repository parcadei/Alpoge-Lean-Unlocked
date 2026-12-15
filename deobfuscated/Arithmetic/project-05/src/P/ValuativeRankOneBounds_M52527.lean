module
public import P.Specialises_M41266

@[expose] public section

noncomputable section
namespace w_arith.exists_symplectic_action_with_shift.IntegralPolynomialModel_1
open w_arith.exists_symplectic_action_with_shift.Core w_arith.exists_symplectic_action_with_shift.four_term_bounds MvPolynomial
namespace bounded_specialization_preserving_vanishing

section Multivariate
variable {γ ι : Type} [Fintype ι] [DecidableEq ι] {b : ℕ}

def place_degree_bound (γ : Type) (a : ι → Fin (b + 1)) : γ ⊕ ι →₀ ℕ := ∑ i, Finsupp.single (.inr i) (a i : ℕ)

omit [DecidableEq ι] in
theorem place_degree_bound_inr (a : ι → Fin (b + 1)) (j : ι) : place_degree_bound γ a (.inr j) = a j := by
  classical
  simp [place_degree_bound, Finsupp.single_apply]

omit [DecidableEq ι] in
theorem monomial_eq_prod_inr (a : ι → Fin (b + 1)) :
    (monomial (place_degree_bound γ a) 1 : MvPolynomial (γ ⊕ ι) ℤ) = ∏ i, X (.inr i) ^ (a i : ℕ) := by
  rw [place_degree_bound, monomial_sum_one]
  exact Finset.prod_congr rfl fun i _ => X_pow_eq_monomial.symm

def generic_bounded_poly (e : (ι → Fin (b + 1)) → γ) : MvPolynomial (γ ⊕ ι) ℤ :=
  ∑ a, X (.inl (e a)) * ∏ i, X (.inr i) ^ (a i : ℕ)

theorem coefficient_height_sum_monomials_le_card {σ α : Type} [Fintype α] (m : α → σ →₀ ℕ) :
    coefficient_height (∑ a, monomial (m a) (1 : ℤ)) ≤ Fintype.card α := by
  classical
  calc coefficient_height (∑ a, monomial (m a) (1 : ℤ))
      = ∑ v ∈ (∑ a, monomial (m a) (1 : ℤ)).support, ∑ a, if m a = v then 1 else 0 := by
        refine Finset.sum_congr rfl fun v _ => ?_
        rw [coeff_sum]
        simp [coeff_monomial]
    _ = ∑ a, ∑ v ∈ (∑ a, monomial (m a) (1 : ℤ)).support, if m a = v then 1 else 0 := Finset.sum_comm
    _ ≤ ∑ _a : α, 1 := Finset.sum_le_sum fun a _ => by
        rw [Finset.sum_ite_eq]
        split_ifs <;> omega
    _ = Fintype.card α := by simp

theorem bounded_generic_polynomial {n : ℕ} (hn : Fintype.card ι ≤ n) (e : (ι → Fin (b + 1)) → γ) :
    Bounded_1 (n * b + 1) (generic_bounded_poly e) := by
  constructor
  · refine totalDegree_finsetSum_le fun a _ => (totalDegree_mul _ _).trans ?_
    have h : (∏ i, X (.inr i) ^ (a i : ℕ) : MvPolynomial (γ ⊕ ι) ℤ).totalDegree ≤ n * b := by
      refine (totalDegree_finsetProd _ _).trans ((Finset.sum_le_card_nsmul _ _ b fun i _ => ?_).trans ?_)
      · rw [totalDegree_X_pow]
        exact Nat.lt_succ_iff.1 (a i).2
      · rw [smul_eq_mul]
        exact Nat.mul_le_mul_right b hn
    rw [totalDegree_X]
    omega
  · have h : generic_bounded_poly e = ∑ a, monomial (Finsupp.single (.inl (e a)) 1 + place_degree_bound γ a) (1 : ℤ) :=
      Finset.sum_congr rfl fun a _ => by rw [monomial_single_add, pow_one, monomial_eq_prod_inr]
    rw [h]
    refine (coefficient_height_sum_monomials_le_card _).trans ?_
    rw [Fintype.card_fun, Fintype.card_fin]
    calc (b + 1) ^ Fintype.card ι ≤ (2 ^ b) ^ n :=
          (Nat.pow_le_pow_left (Nat.succ_le_of_lt (Nat.lt_two_pow_self (n := b))) _).trans
            (Nat.pow_le_pow_right (Nat.two_pow_pos b) hn)
      _ ≤ 2 ^ (n * b + 1) := by
          rw [← pow_mul, mul_comm]
          exact Nat.pow_le_pow_right two_pos (Nat.le_succ _)

theorem specialise_generic_polynomial (e : (ι → Fin (b + 1)) → γ) {c : γ → ℤ} {P : MvPolynomial (Empty ⊕ ι) ℤ}
    (hP : P.totalDegree ≤ b) (hc : ∀ a, c (e a) = P.coeff (place_degree_bound Empty a)) :
    specialise_1 c (generic_bounded_poly e) = P := by
  classical
  have inj : Function.Injective (place_degree_bound Empty : (ι → Fin (b + 1)) → _) := fun a a' h =>
    funext fun j => Fin.ext (by rw [← place_degree_bound_inr (γ := Empty) a j, h, place_degree_bound_inr])
  have sub : P.support ⊆ Finset.univ.image (place_degree_bound Empty : (ι → Fin (b + 1)) → _) := fun v wed_100 => by
    refine Finset.mem_image.2 ⟨fun j => ⟨v (.inr j), Nat.lt_succ_of_le
      (((monomial_le_degreeOf _ wed_100).trans (degreeOf_le_totalDegree _ _)).trans hP)⟩, Finset.mem_univ _, ?_⟩
    ext (x | j)
    · exact x.elim
    · exact place_degree_bound_inr _ j
  calc specialise_1 c (generic_bounded_poly e)
      = ∑ a : ι → Fin (b + 1), monomial (place_degree_bound Empty a) (P.coeff (place_degree_bound Empty a)) := by
        rw [generic_bounded_poly, map_sum]
        refine Finset.sum_congr rfl fun a _ => ?_
        rw [← hc, ← mul_one (c (e a)), ← C_mul_monomial, monomial_eq_prod_inr]
        simp [specialise_1]
    _ = ∑ v ∈ Finset.univ.image (place_degree_bound Empty : (ι → Fin (b + 1)) → _), monomial v (P.coeff v) :=
        (Finset.sum_image (f := fun v => monomial v (P.coeff v)) inj.injOn).symm
    _ = ∑ v ∈ P.support, monomial v (P.coeff v) :=
        (Finset.sum_subset sub fun v _ wed_100 => by rw [notMem_support_iff.1 wed_100, map_zero]).symm
    _ = P := support_sum_monomial_coeff P

end Multivariate

theorem nat_abs_coeff_le_of_unit_torus_bound {σ : Type} {X b : ℕ} {P : MvPolynomial σ ℤ} (h : projective_point_field_condition X b P) (v : σ →₀ ℕ) :
    (P.coeff v).natAbs ≤ X ^ b := by
  by_cases wed_100 : v ∈ P.support
  · exact (Finset.single_le_sum (f := fun a => (P.coeff a).natAbs) (fun _ _ => Nat.zero_le _) wed_100).trans h.2
  · rw [notMem_support_iff.1 wed_100]
    exact Nat.zero_le _

section Univariate
variable {R S : Type} [CommRing R] [CommRing S]

def truncated_coefficient_matrix (g : ℕ → R) (n : ℕ) : Polynomial R := ∑ k ∈ Finset.range n, Polynomial.C (g k) * Polynomial.X ^ k

theorem coeff_sub_principal_part (g : ℕ → R) (n k : ℕ) : (truncated_coefficient_matrix g n).coeff k = if k < n then g k else 0 := by
  simp only [truncated_coefficient_matrix, Polynomial.finsetSum_coeff, Polynomial.coeff_C_mul_X_pow, Finset.sum_ite_eq, Finset.mem_range]

theorem monic_pow_add_truncation (g : ℕ → R) (n : ℕ) : (Polynomial.X ^ n + truncated_coefficient_matrix g n).Monic :=
  Polynomial.monic_X_pow_add ((Polynomial.degree_lt_iff_coeff_zero _ _).2 fun m hm => by
    rw [coeff_sub_principal_part, if_neg (not_lt.2 hm)])

theorem map_truncation (f : R →+* S) {g : ℕ → R} {g' : ℕ → S} {n : ℕ} (h : ∀ k < n, f (g k) = g' k) :
    (truncated_coefficient_matrix g n).map f = truncated_coefficient_matrix g' n := by
  ext k
  rw [Polynomial.coeff_map, coeff_sub_principal_part, coeff_sub_principal_part]
  split_ifs with hk
  · exact h k hk
  · exact map_zero f

variable {σ : Type} {g : ℕ → MvPolynomial σ ℤ} {n m : ℕ}

theorem truncation_height_bound (hg : ∀ k, Bounded_1 m (g k)) (h : n ≤ m) : height_polynomial_bound m (truncated_coefficient_matrix g (n + 1)) := by
  refine ⟨Polynomial.natDegree_le_iff_coeff_eq_zero.2 fun k hk => ?_, fun k => ?_⟩
  · rw [coeff_sub_principal_part, if_neg (by omega)]
  · rw [coeff_sub_principal_part]
    split_ifs
    · exact hg k
    · exact ⟨by simp, by simp⟩

theorem pow_add_truncation_height_bound (hg : ∀ k, Bounded_1 m (g k)) (h : n ≤ m) :
    height_polynomial_bound m (Polynomial.X ^ n + truncated_coefficient_matrix g n) := by
  have e : Polynomial.X ^ n + truncated_coefficient_matrix g n = truncated_coefficient_matrix (fun k => if k < n then g k else 1) (n + 1) := by
    ext1 k
    rw [Polynomial.coeff_add, Polynomial.coeff_X_pow, coeff_sub_principal_part, coeff_sub_principal_part]
    split_ifs <;> first | omega | simp
  rw [e]
  refine truncation_height_bound (fun k => ?_) h
  change Bounded_1 m (if k < n then g k else 1)
  split_ifs
  · exact hg k
  · have one : coefficient_height (∑ _a : Unit, monomial (0 : σ →₀ ℕ) (1 : ℤ)) ≤ Fintype.card Unit :=
      coefficient_height_sum_monomials_le_card fun _ => 0
    rw [Fintype.sum_unique, Fintype.card_unit, ← C_apply, C_1] at one
    exact ⟨by simp, one.trans Nat.one_le_two_pow⟩

end Univariate

structure ValuativeRankOneBounds (Φ B : Type) (s b : ℕ) where
  inv : Φ → Φ
  fr : B → Fin s → Φ
  root : B
  par : B → B
  pos : B → Fin s
  u : B → Φ
  u' : B → Φ
  normalized_coordinate_ratio : B → Φ
  rk : B → Fin (s + 1)
  degree_index : Fin (b + 1)
  bounded_index : Φ → Fin (b + 1)
  adjoin_bound_of_root : (rk root : ℕ) = 0
  step : ∀ β ≠ root, (rk (par β) : ℕ) < rk β ∧ ∀ i ≠ pos β, fr (par β) i = fr β i

variable {Φ B : Type} {s b : ℕ}

theorem finite_valuative_rank_one_bounds [Finite Φ] [Finite B] : Finite (ValuativeRankOneBounds Φ B s b) := by
  refine Finite.of_injective
    (fun σ => (σ.inv, σ.fr, σ.root, σ.par, σ.pos, σ.u, σ.u', σ.normalized_coordinate_ratio, σ.rk, σ.degree_index, σ.bounded_index)) ?_
  rintro ⟨_, _, _, _, _, _, _, _, _, _, _, _, _⟩ ⟨_, _, _, _, _, _, _, _, _, _, _, _, _⟩ e
  simp only [Prod.mk.injEq] at e
  obtain ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩ := e
  rfl

def indexed_auxiliary_poly (B : Type) (s b : ℕ) (j : Bool ⊕ Φ × Bool) (k : ℕ) : MvPolynomial (polynomial_family_space Φ B s b ⊕ Fin s) ℤ :=
  generic_bounded_poly fun a => .inl (j, ⟨k % (b + 1), Nat.mod_lt k b.succ_pos⟩, a)

def ValuativeRankOneBounds.lifted_constraint_subspace (σ : ValuativeRankOneBounds Φ B s b) : ProjectiveImageCriterion (polynomial_family_space Φ B s b) s Φ B where
  dl := indexed_auxiliary_poly B s b (.inl false) 0
  W := Polynomial.X ^ (σ.degree_index : ℕ) + truncated_coefficient_matrix (indexed_auxiliary_poly B s b (.inl true)) σ.degree_index
  el f := truncated_coefficient_matrix (indexed_auxiliary_poly B s b (.inr (f, false))) (b + 1)
  mp f := Polynomial.X ^ (σ.bounded_index f : ℕ) + truncated_coefficient_matrix (indexed_auxiliary_poly B s b (.inr (f, true))) (σ.bounded_index f)
  inv := σ.inv
  fr := σ.fr
  root := σ.root
  par := σ.par
  rk β := σ.rk β
  pos := σ.pos
  P β := generic_bounded_poly fun a => .inr (β, a)
  u := σ.u
  u' := σ.u'
  normalized_coordinate_ratio := σ.normalized_coordinate_ratio
  monic := ⟨monic_pow_add_truncation _ _, fun _ => monic_pow_add_truncation _ _⟩
  algebraic_of_affine_coordinates β := Nat.lt_succ_iff.1 (σ.rk β).2
  adjoin_bound_of_root := σ.adjoin_bound_of_root
  step := σ.step

theorem ValuativeRankOneBounds.lifted_constraint_subspace_coset_condition (σ : ValuativeRankOneBounds Φ B s b) : projective_coset_condition ((s + 1) * b + 1) σ.lifted_constraint_subspace := by
  have coeff : ∀ j k, Bounded_1 ((s + 1) * b + 1) (indexed_auxiliary_poly (Φ := Φ) B s b j k) := fun j k =>
    bounded_generic_polynomial (by simp) _
  have hb : b ≤ (s + 1) * b + 1 := (Nat.le_mul_of_pos_left b s.succ_pos).trans (Nat.le_succ _)
  exact ⟨coeff _ _, pow_add_truncation_height_bound (coeff _) ((Nat.lt_succ_iff.1 σ.degree_index.2).trans hb),
    fun _ => truncation_height_bound (coeff _) hb,
    fun f => pow_add_truncation_height_bound (coeff _) ((Nat.lt_succ_iff.1 (σ.bounded_index f).2).trans hb),
    fun _ => bounded_generic_polynomial (by simp) _⟩

def presentation_polynomials (𝓜 : ProjectiveImageCriterion Empty s Φ B) : Bool ⊕ Φ × Bool → Polynomial (MvPolynomial (Empty ⊕ Fin s) ℤ)
  | .inl false => Polynomial.C 𝓜.dl
  | .inl true => 𝓜.W
  | .inr (f, false) => 𝓜.el f
  | .inr (f, true) => 𝓜.mp f

def projective_weight (b : ℕ) (𝓜 : ProjectiveImageCriterion Empty s Φ B) : polynomial_family_space Φ B s b → ℤ :=
  Sum.elim (fun q => ((presentation_polynomials 𝓜 q.1).coeff q.2.1).coeff (place_degree_bound Empty q.2.2))
    fun q => (𝓜.P q.1).coeff (place_degree_bound Empty q.2)

variable {X : ℕ} {𝓜 : ProjectiveImageCriterion Empty s Φ B}

theorem presentation_coeff_condition (h : projective_model_bound X b 𝓜) (j : Bool ⊕ Φ × Bool) (k : ℕ) : projective_point_field_condition X b ((presentation_polynomials 𝓜 j).coeff k) := by
  rcases j with (_ | _) | ⟨f, _ | _⟩
  · rw [presentation_polynomials, Polynomial.coeff_C]
    split_ifs
    · exact h.1
    · exact ⟨by simp, by simp [coefficient_height]⟩
  · exact h.2.1.2 k
  · exact (h.2.2.1 f).1.2 k
  · exact (h.2.2.1 f).2.2 k

theorem eval_auxiliary_eq_coeff (h : projective_model_bound X b 𝓜) (j : Bool ⊕ Φ × Bool) {k : ℕ} (hk : k < b + 1) :
    specialise_1 (projective_weight b 𝓜) (indexed_auxiliary_poly B s b j k) = (presentation_polynomials 𝓜 j).coeff k :=
  specialise_generic_polynomial _ (presentation_coeff_condition h j k).1 fun a => by
    simp only [projective_weight, Sum.elim_inl, Nat.mod_eq_of_lt hk]

theorem map_presentation_polynomial (h : projective_model_bound X b 𝓜) (j : Bool ⊕ Φ × Bool) (hm : (presentation_polynomials 𝓜 j).Monic)
    (hd : (presentation_polynomials 𝓜 j).natDegree ≤ b) :
    (Polynomial.X ^ (presentation_polynomials 𝓜 j).natDegree + truncated_coefficient_matrix (indexed_auxiliary_poly B s b j) (presentation_polynomials 𝓜 j).natDegree).map
      (specialise_1 (projective_weight b 𝓜)) = presentation_polynomials 𝓜 j := by
  rw [Polynomial.map_add, Polynomial.map_pow, Polynomial.map_X,
    map_truncation _ (g := indexed_auxiliary_poly B s b j) (g' := fun k => (presentation_polynomials 𝓜 j).coeff k) (n := (presentation_polynomials 𝓜 j).natDegree)
      fun k hk => eval_auxiliary_eq_coeff h j (hk.trans (Nat.lt_succ_of_le hd))]
  exact hm.as_sum.symm

def valuative_rank_one_bounds_1 (h : projective_model_bound X b 𝓜) : ValuativeRankOneBounds Φ B s b where
  inv := 𝓜.inv
  fr := 𝓜.fr
  root := 𝓜.root
  par := 𝓜.par
  pos := 𝓜.pos
  u := 𝓜.u
  u' := 𝓜.u'
  normalized_coordinate_ratio := 𝓜.normalized_coordinate_ratio
  rk β := ⟨𝓜.rk β, Nat.lt_succ_of_le (𝓜.algebraic_of_affine_coordinates β)⟩
  degree_index := ⟨𝓜.W.natDegree, Nat.lt_succ_of_le h.2.1.1⟩
  bounded_index f := ⟨(𝓜.mp f).natDegree, Nat.lt_succ_of_le (h.2.2.1 f).2.1⟩
  adjoin_bound_of_root := 𝓜.adjoin_bound_of_root
  step := 𝓜.step

theorem lifted_constraint_subspace_specialises (h : projective_model_bound X b 𝓜) : Specialises_1 (valuative_rank_one_bounds_1 h).lifted_constraint_subspace (projective_weight b 𝓜) 𝓜 where
  tree := ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
  poly := ⟨(eval_auxiliary_eq_coeff h (.inl false) b.succ_pos).trans Polynomial.coeff_C_zero,
    map_presentation_polynomial h (.inl true) 𝓜.monic.1 h.2.1.1,
    fun f => ⟨(map_truncation _ (g := indexed_auxiliary_poly B s b (.inr (f, false))) (g' := fun k => (𝓜.el f).coeff k)
        fun _ hk => eval_auxiliary_eq_coeff h (.inr (f, false)) hk).trans
        (Polynomial.as_sum_range_C_mul_X_pow' (𝓜.el f) (Nat.lt_succ_of_le (h.2.2.1 f).1.1)).symm,
      map_presentation_polynomial h (.inr (f, true)) (𝓜.monic.2 f) (h.2.2.1 f).2.1⟩,
    fun β => specialise_generic_polynomial _ (h.2.2.2 β).1 fun _ => rfl⟩

end bounded_specialization_preserving_vanishing
open bounded_specialization_preserving_vanishing

theorem finite_index_polynomial_bound : number_field_multivariate_condition_4 := by
  intro Φ B _ _ s b
  haveI := finite_valuative_rank_one_bounds (Φ := Φ) (B := B) (s := s) (b := b)
  refine ⟨Set.range ValuativeRankOneBounds.lifted_constraint_subspace, Set.finite_range _, ?_, fun X 𝓜 h =>
    ⟨_, ⟨valuative_rank_one_bounds_1 h, rfl⟩, projective_weight b 𝓜, lifted_constraint_subspace_specialises h, ?_⟩⟩
  · rintro _ ⟨σ, rfl⟩
    exact σ.lifted_constraint_subspace_coset_condition
  · rintro (q | q)
    · exact nat_abs_coeff_le_of_unit_torus_bound (presentation_coeff_condition h q.1 q.2.1) _
    · exact nat_abs_coeff_le_of_unit_torus_bound (h.2.2.2 q.1) _

end w_arith.exists_symplectic_action_with_shift.IntegralPolynomialModel_1
