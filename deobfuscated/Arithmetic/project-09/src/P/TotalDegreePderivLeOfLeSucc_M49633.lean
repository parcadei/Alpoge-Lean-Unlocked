module
public import P.PairCostLeOfMinimal_M14627

@[expose] public section

noncomputable section
namespace w_arith.exists_symplectic_action_with_shift.WittAuxiliaryPolynomial
open MvPolynomial MultivariatePolynomial_2

namespace has_polynomial_relation

variable {p : ℕ} [Fact p.Prime] {K : Type} [Field K]

theorem total_degree_pderiv_le_of_le_succ {σ R : Type} [CommRing R] [DecidableEq σ] (i : σ) (P : MvPolynomial σ R) :
    (pderiv i P).totalDegree ≤ P.totalDegree := by
  conv_lhs => rw [P.as_sum]
  rw [map_sum]
  refine (totalDegree_finsetSum _ _).trans (Finset.sup_le fun d hd => ?_)
  rw [pderiv_monomial]
  refine (totalDegree_monomial_le _ _).trans ((?_ : _ ≤ _).trans (le_totalDegree hd))
  exact Finsupp.sum_le_sum_index tsub_le_self (fun _ _ => monotone_id) (fun _ _ => rfl)

variable {R : Type} [CommRing R] [Algebra K R] {s H : ℕ}

theorem pow_mem_growth_filtration (Φ : PolynomialGrowthFiltration K R s H) {x : R} {a : ℕ} (hx : x ∈ Φ.F a) (n : ℕ) : x ^ n ∈ Φ.F (a * n) := by
  induction n with
  | zero => simpa using Φ.one
  | succ n ih => rw [pow_succ, Nat.mul_succ]; exact Φ.mul ih hx

theorem polynomial_eval_mem_degree_space {σ : Type} [Fintype σ] (Φ : PolynomialGrowthFiltration K R s H) {x : σ → R} (hx : ∀ i, x i ∈ Φ.F 1)
    (Q : MvPolynomial σ (WittVector p K)) : aeval_ad_mul_vec_eq_zero_descends p K x Q ∈ Φ.F Q.totalDegree := by
  classical
  rw [aeval_ad_mul_vec_eq_zero_descends, eval₂_eq']
  refine Submodule.sum_mem _ fun d hd => ?_
  have hc : ((algebraMap K R).comp WittVector.constantCoeff) (Q.coeff d) ∈ Φ.F 0 := by
    rw [RingHom.comp_apply, Algebra.algebraMap_eq_smul_one]; exact Submodule.smul_mem _ _ Φ.one
  have height_bound_prod : ∀ t : Finset σ, ∏ i ∈ t, x i ^ d i ∈ Φ.F (∑ i ∈ t, d i) := by
    intro t
    induction t using Finset.induction_on with
    | empty => simpa using Φ.one
    | insert j t hj ih =>
      rw [Finset.prod_insert hj, Finset.sum_insert hj]
      exact Φ.mul (by simpa using pow_mem_growth_filtration Φ (hx j) (d j)) ih
  have hd' : ∑ i, d i ≤ Q.totalDegree := by
    have := le_totalDegree hd
    rwa [Finsupp.sum_fintype _ _ (by simp)] at this
  exact Φ.mono hd' (by simpa using Φ.mul hc (height_bound_prod Finset.univ))

theorem witt_eval_constant_coeff_1 {A σ : Type} [CommRing A] [Algebra K A] (f : R →ₐ[K] A) (z : σ → WittVector p A)
    (w : σ → R) (hz : ∀ i, (z i).coeff 0 = f (w i)) (Q : MvPolynomial σ (WittVector p K)) :
    (witt_polynomial_eval p K z Q).coeff 0 = f (aeval_ad_mul_vec_eq_zero_descends p K w Q) := by
  change WittVector.constantCoeff (witt_polynomial_eval p K z Q) = f.toRingHom (aeval_ad_mul_vec_eq_zero_descends p K w Q)
  rw [witt_polynomial_eval, eval₂_comp_left, aeval_ad_mul_vec_eq_zero_descends, eval₂_comp_left]
  congr 1
  · ext c
    simp [algebraic_relation_of_cofinite_specializations, WittVector.map_coeff]
  · funext i; simp [hz]

theorem map_witt_polynomial_eval {A B σ : Type} [CommRing A] [Algebra K A] [CommRing B] [Algebra K B] (φ : A →+* B)
    (hφ : ∀ c, φ (algebraMap K A c) = algebraMap K B c) (z : σ → WittVector p A)
    (Q : MvPolynomial σ (WittVector p K)) :
    WittVector.map φ (witt_polynomial_eval p K z Q) = witt_polynomial_eval p K (fun i => WittVector.map φ (z i)) Q := by
  rw [witt_polynomial_eval, eval₂_comp_left, witt_polynomial_eval]
  congr 1
  ext c n
  simp [algebraic_relation_of_cofinite_specializations, WittVector.map_coeff, hφ]


section Construction
variable (p) (m : ℕ)

def witt_vector_from_coordinates {S : Type} [CommRing S] (x₀ : S) (v : ℕ → S) : WittVector p S :=
  WittVector.mk p fun k => Nat.casesOn k x₀ v

def truncate_sequence {S : Type} [Zero S] (n : ℕ) (v : ℕ → S) : ℕ → S := fun k => if k < n then v k else 0

def integral_coordinate_element (R : Type) [CommRing R] (i : Fin s) (n : ℕ) : GradedVanishingFiltration R s m :=
  if h : n < m then X (i, ⟨n, h⟩) else 0

variable {Φ : PolynomialGrowthFiltration K R s H} {g : ℕ} {y : R} {ξ : Fin s → R}

def witt_coordinate_family (y : R) (ξ : Fin s → R) (n : ℕ) (v : ℕ → GradedVanishingFiltration R s m) :
    Option (Fin s) → WittVector p (GradedVanishingFiltration R s m) :=
  fun o => o.elim (witt_vector_from_coordinates p (C y) (truncate_sequence n v)) fun i => witt_vector_from_coordinates p (C (ξ i)) (truncate_sequence n (integral_coordinate_element m R i))

def eval_polynomial_at_coordinate (E : WittPolynomialWitness p K Φ g y ξ) (o : Option (Fin s)) : R :=
  aeval_ad_mul_vec_eq_zero_descends p K (fun o : Option (Fin s) => o.elim y ξ) (pderiv o E.P)

def coordinate_ring_transform (E : WittPolynomialWitness p K Φ g y ξ) (n : ℕ) (v : ℕ → GradedVanishingFiltration R s m) : GradedVanishingFiltration R s m :=
  -C (E.u ^ p ^ (n + 1)) * (∑ i, C (eval_polynomial_at_coordinate p E (some i) ^ p ^ (n + 1)) * integral_coordinate_element m R i n +
    (witt_polynomial_eval p K (witt_coordinate_family p m y ξ n v) E.P).coeff (n + 1))

def modified_polynomial_family (E : WittPolynomialWitness p K Φ g y ξ) : ℕ → ℕ → GradedVanishingFiltration R s m
  | 0 => fun _ => 0
  | n + 1 => fun k => if k = n then coordinate_ring_transform p m E n (modified_polynomial_family E n) else modified_polynomial_family E n k

def model_coefficient (E : WittPolynomialWitness p K Φ g y ξ) (k : ℕ) : GradedVanishingFiltration R s m := modified_polynomial_family p m E (k + 1) k

variable {p m}

omit [Fact p.Prime] in
theorem constant_coeff_eq_initial_value {S : Type} [CommRing S] (x₀ : S) (v : ℕ → S) : (witt_vector_from_coordinates p x₀ v).coeff 0 = x₀ := rfl

omit [Fact p.Prime] in
theorem coeff_succ_cons {S : Type} [CommRing S] (x₀ : S) (v : ℕ → S) (k : ℕ) :
    (witt_vector_from_coordinates p x₀ v).coeff (k + 1) = v k := rfl

theorem truncate_sequence_idempotent {S : Type} [Zero S] (n : ℕ) (v : ℕ → S) : truncate_sequence n (truncate_sequence n v) = truncate_sequence n v := by
  funext k; simp only [truncate_sequence]; split_ifs <;> rfl

theorem evaluation_truncate_sequence (E : WittPolynomialWitness p K Φ g y ξ) (n : ℕ) (v : ℕ → GradedVanishingFiltration R s m) :
    coordinate_ring_transform p m E n (truncate_sequence n v) = coordinate_ring_transform p m E n v := by
  have e : witt_coordinate_family p m y ξ n (truncate_sequence n v) = witt_coordinate_family p m y ξ n v := by
    funext o; simp only [witt_coordinate_family, truncate_sequence_idempotent]
  simp only [coordinate_ring_transform, e]

theorem model_eq_truncated_coefficients (E : WittPolynomialWitness p K Φ g y ξ) (n : ℕ) : modified_polynomial_family p m E n = truncate_sequence n (model_coefficient p m E) := by
  induction n with
  | zero => funext k; simp [modified_polynomial_family, truncate_sequence]
  | succ n ih =>
    funext k
    by_cases hk : k = n
    · subst hk; simp [modified_polynomial_family, truncate_sequence, model_coefficient]
    · have e : modified_polynomial_family p m E (n + 1) k = modified_polynomial_family p m E n k := by simp [modified_polynomial_family, hk]
      rw [e, ih]; simp only [truncate_sequence]
      by_cases h : k < n
      · rw [ite_eq_left h, ite_eq_left (by omega)]
      · rw [ite_eq_right h, ite_eq_right (by omega)]

theorem model_coefficient_recursion (E : WittPolynomialWitness p K Φ g y ξ) (n : ℕ) : model_coefficient p m E n = coordinate_ring_transform p m E n (model_coefficient p m E) := by
  have e : model_coefficient p m E n = coordinate_ring_transform p m E n (modified_polynomial_family p m E n) := by simp [model_coefficient, modified_polynomial_family]
  rw [e, model_eq_truncated_coefficients, evaluation_truncate_sequence]

theorem witt_witness_of_initial_coefficients [CharP K p] (hTop : witt_eval_coefficient_formula p) (E : WittPolynomialWitness p K Φ g y ξ) {A : Type}
    [CommRing A] [Algebra K A] (f : R →ₐ[K] A) (Y : WittVector p A) (x : Fin s → WittVector p A)
    (hY : Y.coeff 0 = f y) (hx : ∀ i, (x i).coeff 0 = f (ξ i))
    (hP : ∀ j ≤ m, (witt_polynomial_eval p K (fun o : Option (Fin s) => o.elim Y x) E.P).coeff j = 0) :
    ∀ n ≤ m, ∀ k < n, Y.coeff (k + 1) =
      eval₂ f.toRingHom (fun v : Fin s × Fin m => (x v.1).coeff (v.2 + 1)) (model_coefficient p m E k) := by
  rcases subsingleton_or_nontrivial A with hA | hA
  · intros; exact Subsingleton.elim _ _
  have : CharP A p := charP_of_injective_algebraMap (algebraMap K A).injective p
  set φ : GradedVanishingFiltration R s m →+* A := eval₂Hom f.toRingHom (fun v : Fin s × Fin m => (x v.1).coeff (v.2 + 1)) with hφ
  have h_loc_18825 : ∀ r, φ (C r) = f r := fun r => by simp [φ]
  have h_loc_7227 : ∀ c, φ (algebraMap K (GradedVanishingFiltration R s m) c) = algebraMap K A c := fun c => by
    rw [MvPolynomial.algebraMap_apply, h_loc_18825]; exact f.commutes c
  have h_loc_6306 : ∀ i n, n < m → φ (integral_coordinate_element m R i n) = (x i).coeff (n + 1) := by
    intro i n h; simp [integral_coordinate_element, h, φ]
  intro n
  induction n with
  | zero => intros; omega
  | succ n ih =>
    intro hn k hk
    have ih' := ih (by omega)
    rcases Nat.lt_succ_iff_lt_or_eq.1 hk with hk | rfl
    · exact ih' k hk
    have trace_bound_of_entry_bounds : ∀ o, OrderedFamilyIso.trdeg_of_independent_coordinate_polynomials k ((fun o : Option (Fin s) => o.elim Y x) o) =
        WittVector.map φ (witt_coordinate_family p m y ξ k (model_coefficient p m E) o) := by
      intro o
      ext j
      rcases o with _ | i <;> rcases j with _ | j
      · simp [OrderedFamilyIso.trdeg_of_independent_coordinate_polynomials, WittVector.map_coeff, witt_coordinate_family, constant_coeff_eq_initial_value, hY, h_loc_18825]
      · simp only [OrderedFamilyIso.trdeg_of_independent_coordinate_polynomials, WittVector.coeff_mk, WittVector.map_coeff, witt_coordinate_family, Option.elim, coeff_succ_cons, truncate_sequence]
        by_cases h : j < k
        · rw [ite_eq_left (by omega), ite_eq_left h, ih' j h]; rfl
        · rw [ite_eq_right (by omega), ite_eq_right h, map_zero]
      · simp [OrderedFamilyIso.trdeg_of_independent_coordinate_polynomials, WittVector.map_coeff, witt_coordinate_family, constant_coeff_eq_initial_value, hx, h_loc_18825]
      · simp only [OrderedFamilyIso.trdeg_of_independent_coordinate_polynomials, WittVector.coeff_mk, WittVector.map_coeff, witt_coordinate_family, Option.elim, coeff_succ_cons, truncate_sequence]
        by_cases h : j < k
        · rw [ite_eq_left (by omega), ite_eq_left h, h_loc_6306 i j (by omega)]
        · rw [ite_eq_right (by omega), ite_eq_right h, map_zero]
    have hT := hTop (WittVector p K) A (Option (Fin s)) (algebraic_relation_of_cofinite_specializations p K A) (fun o => o.elim Y x) E.P k
    change (witt_polynomial_eval p K _ E.P).coeff (k + 1) = ∑ o, (witt_polynomial_eval p K _ (pderiv o E.P)).coeff 0 ^ p ^ (k + 1) * _ +
      (witt_polynomial_eval p K (fun o => OrderedFamilyIso.trdeg_of_independent_coordinate_polynomials k _) E.P).coeff (k + 1) at hT
    rw [hP _ hn, funext trace_bound_of_entry_bounds, ← map_witt_polynomial_eval φ h_loc_7227, WittVector.map_coeff, Fintype.sum_option] at hT
    have h_loc_9611 : ∀ o, (witt_polynomial_eval p K (fun o : Option (Fin s) => o.elim Y x) (pderiv o E.P)).coeff 0 = f (eval_polynomial_at_coordinate p E o) :=
      fun o => witt_eval_constant_coeff_1 f _ _ (by rintro (_ | i) <;> simp [hY, hx]) _
    simp only [h_loc_9611, Option.elim_none, Option.elim_some] at hT
    have hu : f E.u * f (eval_polynomial_at_coordinate p E none) = 1 := by rw [← map_mul, eval_polynomial_at_coordinate, E.hu, map_one]
    change Y.coeff (k + 1) = φ (model_coefficient p m E k)
    rw [model_coefficient_recursion, coordinate_ring_transform, map_mul, map_neg, h_loc_18825, map_add, map_sum]
    simp only [map_mul, h_loc_18825, map_pow, h_loc_6306 _ _ (show k < m by omega)]
    have hq : f E.u ^ p ^ (k + 1) * f (eval_polynomial_at_coordinate p E none) ^ p ^ (k + 1) = 1 := by rw [← mul_pow, hu, one_pow]
    linear_combination (-f E.u ^ p ^ (k + 1)) * hT - Y.coeff (k + 1) * hq

end Construction

section Ball
variable {S : Type} [CommRing S] {Φ : Mri_100 S}

omit [Fact p.Prime] in
theorem filtered_witt_bound_mono (hΦ : Monotone Φ.F) {α m : ℕ} {γ γ' : ℤ} (h : γ ≤ γ') {a : WittVector p S}
    (ha : filtered_witt_bound p Φ α γ m a) : filtered_witt_bound p Φ α γ' m a := fun j hj =>
  hΦ (mul_le_mul_of_nonneg_right (by linarith) (by positivity)) (ha j hj)

theorem teichmuller_add_tail (w : WittVector p S) :
    WittVector.teichmuller p (w.coeff 0) + witt_vector_from_coordinates p 0 (fun k => w.coeff (k + 1)) = w := by
  ext n
  rw [WittVector.coeff_add_of_disjoint]
  · rcases n with _ | n
    · simp [constant_coeff_eq_initial_value]
    · rw [WittVector.teichmuller_coeff_pos _ _ _ (by omega), coeff_succ_cons, zero_add]
  · rintro (_ | n)
    · right; rfl
    · left; exact WittVector.teichmuller_coeff_pos _ _ _ (by omega)

variable [CharP S p]

theorem filtered_witt_bound_mul (hW : polynomial_relation_hypothesis p) (hΦ : Monotone Φ.F) {α m : ℕ} {γ δ : ℤ} {a b : WittVector p S}
    (ha : filtered_witt_bound p Φ α γ m a) (hb : filtered_witt_bound p Φ α δ m b) : filtered_witt_bound p Φ α (γ + δ) m (a * b) := by
  obtain ⟨B, -, hB⟩ := (hW S Φ α m hΦ).1
  exact (hB _ _).1 (B.mul ((hB _ _).2 ha) ((hB _ _).2 hb))

theorem filtered_witt_bound_sum (hW : polynomial_relation_hypothesis p) (hΦ : Monotone Φ.F) {α m : ℕ} {γ : ℤ} {ι : Type} (t : Finset ι)
    {a : ι → WittVector p S} (ha : ∀ i ∈ t, filtered_witt_bound p Φ α γ m (a i)) : filtered_witt_bound p Φ α γ m (∑ i ∈ t, a i) := by
  obtain ⟨B, -, hB⟩ := (hW S Φ α m hΦ).1
  exact (hB _ _).1 (AddSubgroup.sum_mem _ fun i hi => (hB _ _).2 (ha i hi))

theorem filtered_witt_sum_bound (hW : polynomial_relation_hypothesis p) (hΦ : Monotone Φ.F) {α m : ℕ} {ι : Type} (t : Finset ι)
    (a : ι → WittVector p S) {γ τ : ℤ} {j : ℕ} (hj1 : 1 ≤ j) (hjm : j ≤ m)
    (ha : ∀ i ∈ t, filtered_witt_bound p Φ α γ m (a i)) (hc : ∀ i ∈ t, (a i).coeff j ∈ Φ.F τ)
    (hτ : (γ - α + α * j) * (p : ℤ) ^ j ≤ τ) : (∑ i ∈ t, a i).coeff j ∈ Φ.F τ := by
  have h1 := hΦ hτ ((hW S Φ α m hΦ).2.2 γ ι t a ha j hj1 hjm)
  have h2 : ∑ i ∈ t, (a i).coeff j ∈ Φ.F τ := AddSubgroup.sum_mem _ hc
  simpa using add_mem h1 h2

theorem filtered_witt_polynomial_bound (hW : polynomial_relation_hypothesis p) (hT : polynomial_substitution_condition_26) (hΦ : Monotone Φ.F) {α m : ℕ}
    {Λ σ : Type} [CommRing Λ] [Fintype σ] [DecidableEq σ] (c : Λ →+* WittVector p S)
    (hc : ∀ x, filtered_witt_bound p Φ α 0 m (c x)) {κ δ g : ℕ} {a h : σ → WittVector p S}
    (ha : ∀ i, filtered_witt_bound p Φ α κ m (a i)) (hh : ∀ i, filtered_witt_bound p Φ α (-(δ : ℤ)) m (h i))
    (P : MvPolynomial σ Λ) (hP : P.totalDegree ≤ g) :
    filtered_witt_bound p Φ α ((κ * g : ℕ) : ℤ) m (eval₂ c a P) ∧
      filtered_witt_bound p Φ α ((κ * g : ℕ) - 2 * (δ : ℤ)) m
        (eval₂ c (a + h) P - eval₂ c a P - ∑ i, eval₂ c a (pderiv i P) * h i) := by
  obtain ⟨B, weight_le, hB⟩ := (hW S Φ α m hΦ).1
  have := hT Λ (WittVector p S) σ c B κ δ g a h P weight_le (fun x => (hB _ _).2 (hc x))
    (fun i => ⟨(hB _ _).2 (ha i), (hB _ _).2 (hh i)⟩) hP
  exact ⟨(hB _ _).1 this.1, (hB _ _).1 this.2⟩

end Ball

section linear_form_valuation_bound
variable {m g : ℕ} {Φ : PolynomialGrowthFiltration K R s H} {y : R} {ξ : Fin s → R}

theorem witt_filtration_bound_of_monotone [CharP (GradedVanishingFiltration R s m) p] (hW : polynomial_relation_hypothesis p) (h_le_532 : polynomial_substitution_condition_26)
    (E : WittPolynomialWitness p K Φ g y ξ) {α : ℕ} (hα : 8 * g ≤ α) {Ψ : Mri_100 (GradedVanishingFiltration R s m)} (hΨ : Monotone Ψ.F)
    (h_loc_20219 : ∀ (D : ℕ) r, r ∈ Φ.F D → C r ∈ Ψ.F D)
    (h_loc_14330 : ∀ v : Fin s × Fin m,
      X v ∈ Ψ.F ((α * ((v.2 : ℕ) + 1) - relative_degree_index g E.i₀ v.1 : ℤ) * (p : ℤ) ^ ((v.2 : ℕ) + 1)))
    {j : ℕ} (hj : j < m)
    (ih : ∀ k < j, model_coefficient p m E k ∈ Ψ.F ((α * (k + 1) - 3 * g : ℤ) * (p : ℤ) ^ (k + 1))) :
    (witt_polynomial_eval p K (witt_coordinate_family p m y ξ j (model_coefficient p m E)) E.P).coeff (j + 1) ∈
      Ψ.F ((α * (j + 1) - 5 * g : ℤ) * (p : ℤ) ^ (j + 1)) := by
  classical
  set z := witt_coordinate_family p m y ξ j (model_coefficient p m E) with h_arg_1171
  set a : Option (Fin s) → WittVector p (GradedVanishingFiltration R s m) := fun o => WittVector.teichmuller p ((z o).coeff 0)
    with h_loc_17518
  set h : Option (Fin s) → WittVector p (GradedVanishingFiltration R s m) := fun o => witt_vector_from_coordinates p 0 (fun k => (z o).coeff (k + 1))
    with h_arg_10915
  have hz : z = a + h := funext fun o => (teichmuller_add_tail (z o)).symm
  have h_loc_8439 : ∀ o, (z o).coeff 0 = C (o.elim y ξ) := by rintro (_ | i) <;> rfl
  have hα' : (8 * g : ℤ) ≤ α := by exact_mod_cast hα
  have hq : (0 : ℤ) ≤ (p : ℤ) ^ (j + 1) := by positivity
  set τ : ℤ := (α * (j + 1) - 5 * g : ℤ) * (p : ℤ) ^ (j + 1) with h_arg_5288
  have hle : ∀ X : ℤ, X ≤ α * (j + 1) - 5 * g → X * (p : ℤ) ^ (j + 1) ≤ τ :=
    fun X hX => mul_le_mul_of_nonneg_right hX hq
  have hj1 : 1 ≤ j + 1 := by omega
  have hjm : j + 1 ≤ m := by omega
  have hc : ∀ α' x, filtered_witt_bound p Ψ α' 0 m (algebraic_relation_of_cofinite_specializations p K (GradedVanishingFiltration R s m) x) := by
    intro α' x k _
    rw [algebraic_relation_of_cofinite_specializations, WittVector.map_coeff, MvPolynomial.algebraMap_apply]
    refine hΨ (by positivity) (h_loc_20219 0 _ ?_)
    rw [Algebra.algebraMap_eq_smul_one]; exact Submodule.smul_mem _ _ Φ.one
  have ha : ∀ α' o, filtered_witt_bound p Ψ α' ((1 : ℕ) : ℤ) m (a o) := by
    intro α' o k _
    rcases k with _ | k
    · simp only [h_loc_17518, WittVector.teichmuller_coeff_zero, h_loc_8439]
      have : o.elim y ξ ∈ Φ.F 1 := by rcases o with _ | i; exacts [E.mem.1, E.mem.2.1 i]
      simpa using h_loc_20219 1 _ this
    · rw [h_loc_17518, WittVector.teichmuller_coeff_pos _ _ _ (by omega)]; exact zero_mem _
  have hh : ∀ o, filtered_witt_bound p Ψ α (-((3 * g : ℕ) : ℤ)) m (h o) := by
    intro o k hk
    rcases k with _ | k
    · exact zero_mem _
    rw [h_arg_10915, coeff_succ_cons]
    rcases o with _ | i
    · change truncate_sequence j (model_coefficient p m E) k ∈ _
      simp only [truncate_sequence]
      split_ifs with hkj
      · exact hΨ (le_of_eq (by push_cast; ring)) (ih k hkj)
      · exact zero_mem _
    · change truncate_sequence j (integral_coordinate_element m R i) k ∈ _
      simp only [truncate_sequence]
      split_ifs with hkj
      · have hX := h_loc_14330 (i, ⟨k, by omega⟩)
        rw [show integral_coordinate_element m R i k = X (i, ⟨k, by omega⟩) by simp [integral_coordinate_element, show k < m by omega]]
        refine hΨ ?_ hX
        have : (3 * g : ℤ) ≤ relative_degree_index g E.i₀ i := by
          unfold relative_degree_index; split_ifs <;> push_cast <;> omega
        push_cast
        exact mul_le_mul_of_nonneg_right (by linarith) (by positivity)
      · exact zero_mem _
  have h_loc_4860 : ∀ o, (h o).coeff (j + 1) = 0 := by
    intro o
    rw [h_arg_10915, coeff_succ_cons]
    rcases o with _ | i
    · change truncate_sequence j (model_coefficient p m E) j = 0; simp [truncate_sequence]
    · change truncate_sequence j (integral_coordinate_element m R i) j = 0; simp [truncate_sequence]
  have h_le_6047 : E.P.totalDegree ≤ g := E.deg.le
  have exists_weighted_homogeneous_monic_relation : ∀ o, (pderiv o E.P).totalDegree ≤ g := fun o => (total_degree_pderiv_le_of_le_succ o E.P).trans h_le_6047
  have hI : ∀ Q : MvPolynomial (Option (Fin s)) (WittVector p K), Q.totalDegree ≤ g →
      witt_coefficient_condition Ψ (g : ℤ) m (witt_polynomial_eval p K a Q) := by
    intro Q hQ k hk
    have := (filtered_witt_polynomial_bound hW h_le_532 hΨ (α := 0) (algebraic_relation_of_cofinite_specializations p K (GradedVanishingFiltration R s m)) (hc 0) (κ := 1) (δ := 0)
      (h := 0) (ha 0) (fun _ k _ => by simp) Q hQ).1 k hk
    simpa [witt_polynomial_eval] using this
  have hball := (hW (GradedVanishingFiltration R s m) Ψ α m hΨ).2.1
  have h_loc_4697 : (witt_polynomial_eval p K a E.P).coeff 0 = 0 := by
    rw [witt_eval_constant_coeff_1 (IsScalarTower.toAlgHom K R (GradedVanishingFiltration R s m)) a (fun o => o.elim y ξ)
      (fun o => by simp [h_loc_17518, h_loc_8439, MvPolynomial.algebraMap_eq]) E.P, E.zero, map_zero]
  have hPa : filtered_witt_bound p Ψ α ((g : ℤ) - α) m (witt_polynomial_eval p K a E.P) := (hball _ _ (hI _ h_le_6047)).2 h_loc_4697
  set b : Option (Fin s) → WittVector p (GradedVanishingFiltration R s m) := fun o => witt_polynomial_eval p K a (pderiv o E.P) with h_arg_12842
  set tb : Option (Fin s) → WittVector p (GradedVanishingFiltration R s m) := fun o => WittVector.teichmuller p ((b o).coeff 0)
    with h_arg_1335
  set vb : Option (Fin s) → WittVector p (GradedVanishingFiltration R s m) := fun o => witt_vector_from_coordinates p 0 (fun k => (b o).coeff (k + 1))
    with h_arg_4651
  have denominator_mul_height_le_prod : ∀ o, filtered_witt_bound p Ψ α (g : ℤ) m (tb o) := by
    intro o
    refine (hball _ _ fun k hk => ?_).1
    rcases k with _ | k
    · simpa [h_arg_1335] using hI _ (exists_weighted_homogeneous_monic_relation o) 0 (Nat.zero_le _)
    · rw [h_arg_1335, WittVector.teichmuller_coeff_pos _ _ _ (by omega)]; exact zero_mem _
  have hvb : ∀ o, filtered_witt_bound p Ψ α ((g : ℤ) - α) m (vb o) := by
    intro o
    refine (hball _ _ (fun k hk => ?_)).2 rfl
    rcases k with _ | k
    · exact zero_mem _
    · rw [h_arg_4651, coeff_succ_cons]; exact hI _ (exists_weighted_homogeneous_monic_relation o) (k + 1) hk
  have hR := (filtered_witt_polynomial_bound hW h_le_532 hΨ (α := α) (algebraic_relation_of_cofinite_specializations p K (GradedVanishingFiltration R s m)) (hc α) (κ := 1) (δ := 3 * g)
    (ha α) hh E.P h_le_6047).2
  have hsplit : witt_polynomial_eval p K z E.P = witt_polynomial_eval p K a E.P + ∑ o, tb o * h o + ∑ o, vb o * h o +
      (eval₂ (algebraic_relation_of_cofinite_specializations p K (GradedVanishingFiltration R s m)) (a + h) E.P - eval₂ (algebraic_relation_of_cofinite_specializations p K (GradedVanishingFiltration R s m)) a E.P -
        ∑ o, eval₂ (algebraic_relation_of_cofinite_specializations p K (GradedVanishingFiltration R s m)) a (pderiv o E.P) * h o) := by
    have e : ∀ o, eval₂ (algebraic_relation_of_cofinite_specializations p K (GradedVanishingFiltration R s m)) a (pderiv o E.P) * h o = tb o * h o + vb o * h o := by
      intro o; rw [← add_mul]; exact congrArg (· * h o) (teichmuller_add_tail (b o)).symm
    rw [Finset.sum_congr rfl fun o _ => e o, Finset.sum_add_distrib, hz]
    simp only [witt_polynomial_eval]
    abel
  rw [hsplit]
  have pol_110 : filtered_witt_bound p Ψ α (g : ℤ) m (witt_polynomial_eval p K a E.P) := filtered_witt_bound_mono hΨ (by linarith) hPa
  have polynomial_relation_iff : filtered_witt_bound p Ψ α ((g : ℤ) + -((3 * g : ℕ) : ℤ)) m (∑ o, tb o * h o) :=
    filtered_witt_bound_sum hW hΨ _ fun o _ => filtered_witt_bound_mul hW hΨ (denominator_mul_height_le_prod o) (hh o)
  have combined_bound_eq : filtered_witt_bound p Ψ α (((g : ℤ) - α) + -((3 * g : ℕ) : ℤ)) m (∑ o, vb o * h o) :=
    filtered_witt_bound_sum hW hΨ _ fun o _ => filtered_witt_bound_mul hW hΨ (hvb o) (hh o)
  have c1 : (witt_polynomial_eval p K a E.P).coeff (j + 1) ∈ Ψ.F τ :=
    hΨ (hle _ (by push_cast; linarith)) (hPa (j + 1) hjm)
  have c2 : (∑ o, tb o * h o).coeff (j + 1) ∈ Ψ.F τ := by
    refine filtered_witt_sum_bound hW hΨ _ _ (γ := (g : ℤ) + -((3 * g : ℕ) : ℤ)) hj1 hjm
      (fun o _ => filtered_witt_bound_mul hW hΨ (denominator_mul_height_le_prod o) (hh o)) (fun o _ => ?_) (hle _ (by push_cast; linarith))
    rw [h_arg_1335, teichmuller_mul_coeff_2, h_loc_4860, mul_zero]; exact zero_mem _
  have curve_point_vanishing_of_fiber_hypotheses : (∑ o, vb o * h o).coeff (j + 1) ∈ Ψ.F τ :=
    filtered_witt_sum_bound hW hΨ _ _ (γ := ((g : ℤ) - α) + -((3 * g : ℕ) : ℤ)) hj1 hjm
      (fun o _ => filtered_witt_bound_mul hW hΨ (hvb o) (hh o))
      (fun o _ => hΨ (hle _ (by push_cast; linarith)) (filtered_witt_bound_mul hW hΨ (hvb o) (hh o) (j + 1) hjm))
      (hle _ (by push_cast; linarith))
  have integer_ring_criterion_of_saturation := hΨ (hle _ (by push_cast; linarith)) (hR (j + 1) hjm)
  have integral_base_eq := filtered_witt_bound_mono hΨ (γ' := (g : ℤ)) (by push_cast; linarith) hR
  have := filtered_witt_sum_bound hW hΨ (Finset.univ : Finset (Fin 4)) ![witt_polynomial_eval p K a E.P, ∑ o, tb o * h o,
      ∑ o, vb o * h o, eval₂ (algebraic_relation_of_cofinite_specializations p K (GradedVanishingFiltration R s m)) (a + h) E.P - eval₂ (algebraic_relation_of_cofinite_specializations p K (GradedVanishingFiltration R s m)) a E.P -
        ∑ o, eval₂ (algebraic_relation_of_cofinite_specializations p K (GradedVanishingFiltration R s m)) a (pderiv o E.P) * h o] (γ := (g : ℤ)) hj1 hjm
    (by intro i _; fin_cases i
        · exact pol_110
        · exact filtered_witt_bound_mono hΨ (by push_cast; linarith) polynomial_relation_iff
        · exact filtered_witt_bound_mono hΨ (by push_cast; linarith) combined_bound_eq
        · exact integral_base_eq)
    (by intro i _; fin_cases i
        · exact c1
        · exact c2
        · exact curve_point_vanishing_of_fiber_hypotheses
        · exact integer_ring_criterion_of_saturation)
    (hle _ (by push_cast; linarith))
  simpa [Fin.sum_univ_four, add_assoc] using this

theorem graded_witt_evaluation_bound [CharP (GradedVanishingFiltration R s m) p] (hW : polynomial_relation_hypothesis p) (h_le_532 : polynomial_substitution_condition_26)
    (E : WittPolynomialWitness p K Φ g y ξ) {α : ℕ} (hα : 8 * g ≤ α) {Ψ : Mri_100 (GradedVanishingFiltration R s m)} (hΨ : Monotone Ψ.F)
    (h_loc_20219 : ∀ (D : ℕ) r, r ∈ Φ.F D → C r ∈ Ψ.F D)
    (h_loc_14330 : ∀ v : Fin s × Fin m,
      X v ∈ Ψ.F ((α * ((v.2 : ℕ) + 1) - relative_degree_index g E.i₀ v.1 : ℤ) * (p : ℤ) ^ ((v.2 : ℕ) + 1)))
    (hg : 0 < g) (j : ℕ) (hj : j < m) :
    C (E.M' ^ p ^ (j + 1)) * model_coefficient p m E j ∈ Ψ.F ((α * (j + 1) - 4 * g : ℤ) * (p : ℤ) ^ (j + 1)) ∧
      model_coefficient p m E j ∈ Ψ.F ((α * (j + 1) - 3 * g : ℤ) * (p : ℤ) ^ (j + 1)) := by
  induction j using Nat.strong_induction_on with
  | _ j IH =>
  have hT := witt_filtration_bound_of_monotone hW h_le_532 E hα hΨ h_loc_20219 h_loc_14330 hj fun k hk => (IH k hk (by omega)).2
  have hx1 : ∀ o : Option (Fin s), o.elim y ξ ∈ Φ.F 1 := by
    rintro (_ | i); exacts [E.mem.1, E.mem.2.1 i]
  have exists_bounded_automorphy_factor_1 : ∀ o, eval_polynomial_at_coordinate p E o ∈ Φ.F (g - 1) := fun o =>
    Φ.mono (by have := total_degree_pderiv_le_of_le_succ o E.P; have := E.deg; omega) (polynomial_eval_mem_degree_space Φ hx1 _)
  have hM : E.M ∈ Φ.F g := neg_mem (Φ.mono (by omega) (Φ.mul E.mem.2.2.1 (exists_bounded_automorphy_factor_1 (some E.i₀))))
  have hw : -E.u' ∈ Φ.F 1 := neg_mem E.mem.2.2.2
  have h_loc_8730 : E.M' * E.u = -E.u' := by
    have := E.hu; simp only [WittPolynomialWitness.M']; linear_combination (-E.u') * this
  have h_loc_10984 : E.M * E.M' = 1 := by
    have h1 := E.hu; have h2 := E.hu'; simp only [WittPolynomialWitness.M, WittPolynomialWitness.M']
    linear_combination (E.u' * aeval_ad_mul_vec_eq_zero_descends p K (fun o : Option (Fin s) => o.elim y ξ) (pderiv (some E.i₀) E.P)) * h1 + h2
  set q := p ^ (j + 1) with h_arg_1052
  have hq : (0 : ℤ) ≤ (p : ℤ) ^ (j + 1) := by positivity
  set S := ∑ i, C (eval_polynomial_at_coordinate p E (some i) ^ q) * integral_coordinate_element m R i j
  set T := (witt_polynomial_eval p K (witt_coordinate_family p m y ξ j (model_coefficient p m E)) E.P).coeff (j + 1)
  have key : C (E.M' ^ q) * model_coefficient p m E j = -(C ((-E.u') ^ q) * (S + T)) := by
    rw [model_coefficient_recursion, coordinate_ring_transform, ← h_loc_8730, mul_pow, map_mul]; ring
  have hS : C ((-E.u') ^ q) * S ∈ Ψ.F ((α * (j + 1) - 4 * g : ℤ) * (p : ℤ) ^ (j + 1)) := by
    rw [Finset.mul_sum]
    refine AddSubgroup.sum_mem _ fun i _ => ?_
    rw [← mul_assoc, ← map_mul, ← mul_pow]
    have hX := h_loc_14330 (i, ⟨j, hj⟩)
    rw [show integral_coordinate_element m R i j = X (i, ⟨j, hj⟩) by simp [integral_coordinate_element, hj]]
    by_cases hi : i = E.i₀
    · subst hi
      have h1 : -E.u' * eval_polynomial_at_coordinate p E (some E.i₀) = -1 := by
        have := E.hu'; simp only [eval_polynomial_at_coordinate]; linear_combination -this
      rw [h1]
      have hC := h_loc_20219 _ _ (pow_mem_growth_filtration Φ (neg_mem Φ.one) q)
      refine hΨ (le_of_eq ?_) (Ψ.mul hC hX)
      simp [relative_degree_index]
    · have hC := h_loc_20219 _ _ (pow_mem_growth_filtration Φ (Φ.mono (show 1 + (g - 1) ≤ 4 * g by omega) (Φ.mul hw (exists_bounded_automorphy_factor_1 (some i)))) q)
      refine hΨ (le_of_eq ?_) (Ψ.mul hC hX)
      simp only [relative_degree_index, ite_eq_right hi, h_arg_1052]; push_cast; ring
  have h_loc_23 : C ((-E.u') ^ q) * T ∈ Ψ.F ((α * (j + 1) - 4 * g : ℤ) * (p : ℤ) ^ (j + 1)) := by
    have hC := h_loc_20219 _ _ (pow_mem_growth_filtration Φ hw q)
    refine hΨ ?_ (Ψ.mul hC hT)
    have hg' : (1 : ℤ) ≤ g := by exact_mod_cast hg
    rw [h_arg_1052]; push_cast; nlinarith
  have h1 : C (E.M' ^ q) * model_coefficient p m E j ∈ Ψ.F ((α * (j + 1) - 4 * g : ℤ) * (p : ℤ) ^ (j + 1)) := by
    have := add_mem hS h_loc_23
    rw [← mul_add] at this
    rw [key]; exact neg_mem this
  refine ⟨h1, ?_⟩
  have e : model_coefficient p m E j = C (E.M ^ q) * (C (E.M' ^ q) * model_coefficient p m E j) := by
    rw [← mul_assoc, ← map_mul, ← mul_pow, h_loc_10984, one_pow, map_one, one_mul]
  rw [e]
  refine hΨ (le_of_eq ?_) (Ψ.mul (h_loc_20219 _ _ (pow_mem_growth_filtration Φ hM q)) h1)
  rw [h_arg_1052]; push_cast; ring

end linear_form_valuation_bound

end has_polynomial_relation

open has_polynomial_relation in
theorem polynomial_relation_of_char (p : ℕ) [Fact p.Prime] (K : Type) [Field K] [CharP K p] : has_polynomial_relation p K := by
  intro hW h_le_532 hTop h_arg_10094 s g H m R _ _ Φ y ξ E hg
  refine ⟨fun j => model_coefficient p m E j, fun α hα j => ?_, fun A _ _ f Y x hY hx hP j =>
    witt_witness_of_initial_coefficients hTop E f Y x hY hx hP (j + 1) j.isLt j (Nat.lt_succ_self _)⟩
  obtain ⟨Ψ, h_mono_7, hΨ, h_loc_20219, h_loc_14330⟩ := h_arg_10094 s H m g α R Φ E.i₀
  rcases subsingleton_or_nontrivial R with hR | hR
  · have : Subsingleton (GradedVanishingFiltration R s m) := ⟨fun a b => by ext; exact Subsingleton.elim _ _⟩
    exact (hΨ _ _).1 (by rw [Subsingleton.elim (C _ * _) 0]; exact zero_mem _)
  have : CharP (GradedVanishingFiltration R s m) p := charP_of_injective_algebraMap (algebraMap K (GradedVanishingFiltration R s m)).injective p
  exact (hΨ _ _).1 (graded_witt_evaluation_bound hW h_le_532 E hα h_mono_7 h_loc_20219 h_loc_14330 hg j j.isLt).1

end w_arith.exists_symplectic_action_with_shift.WittAuxiliaryPolynomial
