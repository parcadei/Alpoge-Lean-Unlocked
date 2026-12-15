module
public import P.ExistsGeometricBoundOfGenerators_M09459
public import P.Sized_M89556

@[expose] public section

noncomputable section
namespace w_arith.Variants_1.PrimeFamilyCompatibility.RelatedMatrixImages.rational_shadow_condition
open Polynomial w_arith.V w_arith.V.EffectiveForm_1 w_arith.V.CoprimeSumHypotheses w_arith.Variants_1.PrimeFamilyCompatibility.RelatedMatrixImages.PolynomialSpecialization_14
open w_arith.number_field_dedekind_domain_condition.ExplicitInequalities_1.Sized_1 (iterated_polynomial_size dedekind_number_field_condition_holds_2)

section Linear
variable {γ σ S : Type} [Fintype γ] [Field S] {s r : ℕ}
  (𝒮 : MonicPolynomialSystem γ s (σ ⊕ Fin r)) (c : γ → S) (t : Fin s → S) (ϑ : S)

def eval_polynomial_tower (z : γ ⊕ Fin s → S) (h : Polynomial (MvPolynomial (γ ⊕ Fin s) ℤ)) : S :=
  ∑ k, z k * eval_polynomial_mv_polynomial c t ϑ (h.sum fun n b => Polynomial.monomial n (MvPolynomial.pderiv k b))

theorem fiber_sum_eq_coordinate (z : γ ⊕ Fin s → S) (f : Polynomial (MvPolynomial (γ ⊕ Fin s) ℤ)) :
    𝒮.finsum_over_fiber_eq_base_add_ite c t ϑ z f = eval_polynomial_tower c t ϑ z f -
      eval_polynomial_mv_polynomial c t ϑ (derivative f) * eval_polynomial_tower c t ϑ z 𝒮.W / eval_polynomial_mv_polynomial c t ϑ (derivative 𝒮.W) := rfl

theorem directional_eval_add_1 (z z' : γ ⊕ Fin s → S) (h : Polynomial (MvPolynomial (γ ⊕ Fin s) ℤ)) :
    eval_polynomial_tower c t ϑ (z + z') h = eval_polynomial_tower c t ϑ z h + eval_polynomial_tower c t ϑ z' h := by
  simp only [eval_polynomial_tower, Pi.add_apply, add_mul, Finset.sum_add_distrib]

theorem directional_eval_smul (a : S) (z : γ ⊕ Fin s → S) (h : Polynomial (MvPolynomial (γ ⊕ Fin s) ℤ)) :
    eval_polynomial_tower c t ϑ (a • z) h = a * eval_polynomial_tower c t ϑ z h := by
  simp only [eval_polynomial_tower, Pi.smul_apply, smul_eq_mul, Finset.mul_sum, mul_assoc]

theorem directional_eval_zero (h : Polynomial (MvPolynomial (γ ⊕ Fin s) ℤ)) : eval_polynomial_tower c t ϑ 0 h = 0 := by
  simp [eval_polynomial_tower]

theorem extended_substitution_add (z z' : γ ⊕ Fin s → S) (l : σ ⊕ Fin r) :
    𝒮.extended_substitution c t ϑ (z + z') l = 𝒮.extended_substitution c t ϑ z l + 𝒮.extended_substitution c t ϑ z' l := by
  simp only [MonicPolynomialSystem.extended_substitution, fiber_sum_eq_coordinate, directional_eval_add_1]
  ring

theorem extended_substitution_smul (a : S) (z : γ ⊕ Fin s → S) (l : σ ⊕ Fin r) :
    𝒮.extended_substitution c t ϑ (a • z) l = a * 𝒮.extended_substitution c t ϑ z l := by
  simp only [MonicPolynomialSystem.extended_substitution, fiber_sum_eq_coordinate, directional_eval_smul]
  ring

theorem extended_substitution_zero (l : σ ⊕ Fin r) : 𝒮.extended_substitution c t ϑ 0 l = 0 := by
  simp [MonicPolynomialSystem.extended_substitution, fiber_sum_eq_coordinate, directional_eval_zero]

theorem extended_substitution_sum_smul {β : Type} (u : Finset β) (a : β → S) (z : β → γ ⊕ Fin s → S) (l : σ ⊕ Fin r) :
    𝒮.extended_substitution c t ϑ (∑ b ∈ u, a b • z b) l = ∑ b ∈ u, a b * 𝒮.extended_substitution c t ϑ (z b) l := by
  classical
  induction u using Finset.induction_on with
  | empty => simpa using extended_substitution_zero 𝒮 c t ϑ l
  | insert b u hb ih => rw [Finset.sum_insert hb, Finset.sum_insert hb, extended_substitution_add, extended_substitution_smul, ih]

theorem extended_substitution_expand (z : γ → S) (y : Fin s → S) (l : σ ⊕ Fin r) :
    𝒮.extended_substitution c t ϑ (Sum.elim z y) l = 𝒮.extended_substitution c t ϑ (Sum.elim z 0) l +
      ∑ j, y j * 𝒮.extended_substitution c t ϑ (Sum.elim 0 (Pi.single j 1)) l := by
  have h : Sum.elim z y = Sum.elim z 0 + ∑ j ∈ Finset.univ, y j • Sum.elim (0 : γ → S) (Pi.single j 1) := by
    funext k
    cases k with
    | inl k => simp [Finset.sum_apply]
    | inr k => simp [Finset.sum_apply, Pi.single_apply]
  rw [h, extended_substitution_add, extended_substitution_sum_smul]

theorem extended_substitution_sum {β : Type} [Fintype β] (y' : β → S) (z : β → γ → S) (l : σ ⊕ Fin r) :
    𝒮.extended_substitution c t ϑ (Sum.elim (∑ b, y' b • z b) 0) l = ∑ b, y' b * 𝒮.extended_substitution c t ϑ (Sum.elim (z b) 0) l := by
  have h : Sum.elim (∑ b, y' b • z b) (0 : Fin s → S) = ∑ b ∈ Finset.univ, y' b • Sum.elim (z b) 0 := by
    funext k
    cases k with
    | inl k => simp [Finset.sum_apply]
    | inr k => simp [Finset.sum_apply]
  rw [h, extended_substitution_sum_smul]

end Linear

section DifferentialCoordinateSystem
variable {γ σ π : Type} [Fintype γ] {s r : ℕ} (𝒮 : MonicPolynomialSystem γ s (σ ⊕ Fin r)) (emb : γ → π)

def lift (h : Polynomial (MvPolynomial (γ ⊕ Fin s) ℤ)) : Polynomial (MvPolynomial (π ⊕ Fin s) ℤ) :=
  h.map (MvPolynomial.rename (Sum.map emb id)).toRingHom

def substitute_polynomial_coefficients (Z : γ ⊕ Fin s → MvPolynomial (π ⊕ Fin s) ℤ) (h : Polynomial (MvPolynomial (γ ⊕ Fin s) ℤ)) :
    Polynomial (MvPolynomial (π ⊕ Fin s) ℤ) :=
  ∑ k, C (Z k) * lift emb (h.sum fun n b => Polynomial.monomial n (MvPolynomial.pderiv k b))

def substitute_coefficients_1 (Z : γ ⊕ Fin s → MvPolynomial (π ⊕ Fin s) ℤ) (h : Polynomial (MvPolynomial (γ ⊕ Fin s) ℤ)) :
    Polynomial (MvPolynomial (π ⊕ Fin s) ℤ) :=
  substitute_polynomial_coefficients emb Z h * lift emb (derivative 𝒮.W) - lift emb (derivative h) * substitute_polynomial_coefficients emb Z 𝒮.W

def substitution_coordinate_polynomial (Z : γ ⊕ Fin s → MvPolynomial (π ⊕ Fin s) ℤ) (l : σ ⊕ Fin r) : Polynomial (MvPolynomial (π ⊕ Fin s) ℤ) :=
  substitute_coefficients_1 𝒮 emb Z (𝒮.A l) * lift emb 𝒮.B - substitute_coefficients_1 𝒮 emb Z 𝒮.B * lift emb (𝒮.A l)

variable {K : Type} [Field K] (p : π → K) (t : Fin s → K) (θ : K)

omit [Fintype γ] in
theorem eval_rename_matrix (h : Polynomial (MvPolynomial (γ ⊕ Fin s) ℤ)) :
    eval_polynomial_mv_polynomial p t θ (lift emb h) = eval_polynomial_mv_polynomial (p ∘ emb) t θ h := by
  unfold eval_polynomial_mv_polynomial lift
  rw [eval₂_map]
  congr 1
  refine MvPolynomial.ringHom_ext (fun n => ?_) (fun i => ?_)
  · simp [eval_nested_mv_polynomial]
  · cases i <;> simp [eval_nested_mv_polynomial]

theorem nested_eval_substitution (Z : γ ⊕ Fin s → MvPolynomial (π ⊕ Fin s) ℤ) (h : Polynomial (MvPolynomial (γ ⊕ Fin s) ℤ)) :
    eval_polynomial_mv_polynomial p t θ (substitute_polynomial_coefficients emb Z h) = eval_polynomial_tower (p ∘ emb) t θ (fun k => eval_nested_mv_polynomial p t (Z k)) h := by
  unfold substitute_polynomial_coefficients eval_polynomial_tower
  rw [show eval_polynomial_mv_polynomial p t θ = fun a => a.eval₂ (eval_nested_mv_polynomial p t) θ from rfl]
  simp only [eval₂_finsetSum, eval₂_mul, eval₂_C]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [← eval_rename_matrix emb p t θ]
  rfl

theorem nested_eval_fiber_sum (Z : γ ⊕ Fin s → MvPolynomial (π ⊕ Fin s) ℤ) (h : Polynomial (MvPolynomial (γ ⊕ Fin s) ℤ))
    (hW : eval_polynomial_mv_polynomial (p ∘ emb) t θ (derivative 𝒮.W) ≠ 0) :
    eval_polynomial_mv_polynomial p t θ (substitute_coefficients_1 𝒮 emb Z h) =
      𝒮.finsum_over_fiber_eq_base_add_ite (p ∘ emb) t θ (fun k => eval_nested_mv_polynomial p t (Z k)) h * eval_polynomial_mv_polynomial (p ∘ emb) t θ (derivative 𝒮.W) := by
  have e : ∀ a b : Polynomial (MvPolynomial (π ⊕ Fin s) ℤ), eval_polynomial_mv_polynomial p t θ (a * b) = eval_polynomial_mv_polynomial p t θ a * eval_polynomial_mv_polynomial p t θ b :=
    fun a b => eval₂_mul _ _
  have e' : ∀ a b : Polynomial (MvPolynomial (π ⊕ Fin s) ℤ), eval_polynomial_mv_polynomial p t θ (a - b) = eval_polynomial_mv_polynomial p t θ a - eval_polynomial_mv_polynomial p t θ b :=
    fun a b => eval₂_sub _
  rw [substitute_coefficients_1, e', e, e, nested_eval_substitution, nested_eval_substitution, eval_rename_matrix, eval_rename_matrix, fiber_sum_eq_coordinate]
  field_simp

theorem eval_nested_substitution_1 (Z : γ ⊕ Fin s → MvPolynomial (π ⊕ Fin s) ℤ) (l : σ ⊕ Fin r)
    (hW : eval_polynomial_mv_polynomial (p ∘ emb) t θ (derivative 𝒮.W) ≠ 0) (hA : eval_polynomial_mv_polynomial (p ∘ emb) t θ (𝒮.A l) ≠ 0)
    (hB : eval_polynomial_mv_polynomial (p ∘ emb) t θ 𝒮.B ≠ 0) :
    eval_polynomial_mv_polynomial p t θ (substitution_coordinate_polynomial 𝒮 emb Z l) = 𝒮.extended_substitution (p ∘ emb) t θ (fun k => eval_nested_mv_polynomial p t (Z k)) l *
      (eval_polynomial_mv_polynomial (p ∘ emb) t θ (derivative 𝒮.W) * eval_polynomial_mv_polynomial (p ∘ emb) t θ (𝒮.A l) * eval_polynomial_mv_polynomial (p ∘ emb) t θ 𝒮.B) := by
  have e : ∀ a b : Polynomial (MvPolynomial (π ⊕ Fin s) ℤ), eval_polynomial_mv_polynomial p t θ (a * b) = eval_polynomial_mv_polynomial p t θ a * eval_polynomial_mv_polynomial p t θ b :=
    fun a b => eval₂_mul _ _
  have e' : ∀ a b : Polynomial (MvPolynomial (π ⊕ Fin s) ℤ), eval_polynomial_mv_polynomial p t θ (a - b) = eval_polynomial_mv_polynomial p t θ a - eval_polynomial_mv_polynomial p t θ b :=
    fun a b => eval₂_sub _
  rw [substitution_coordinate_polynomial, e', e, e, nested_eval_fiber_sum 𝒮 emb p t θ Z _ hW, nested_eval_fiber_sum 𝒮 emb p t θ Z _ hW,
    eval_rename_matrix, eval_rename_matrix, MonicPolynomialSystem.extended_substitution]
  field_simp

end DifferentialCoordinateSystem

section CommonModulusApproximation_1

theorem bounded_rename_of_injective_1 {α β : Type} {f : α → β} (hf : Function.Injective f) {b : ℕ}
    {P : MvPolynomial α ℤ} (hP : Bounded_1 b P) : Bounded_1 b (MvPolynomial.rename f P) := by
  classical
  refine ⟨(MvPolynomial.totalDegree_rename_le f P).trans hP.1, ?_⟩
  rw [MvPolynomial.support_rename_of_injective hf,
    Finset.sum_image fun a _ b _ h => Finsupp.mapDomain_injective hf h]
  simp_rw [MvPolynomial.coeff_rename_mapDomain f hf]
  exact hP.2

private theorem polynomial_size_sum_le_1 {α ι : Type} (u : Finset ι) (f : ι → MvPolynomial α ℤ) :
    iterated_polynomial_size (∑ i ∈ u, f i) ≤ ∑ i ∈ u, iterated_polynomial_size (f i) := by
  classical
  induction u using Finset.induction_on with
  | empty => simp [iterated_polynomial_size]
  | insert a u ha ih =>
    rw [Finset.sum_insert ha, Finset.sum_insert ha]
    exact (dedekind_number_field_condition_holds_2 _ _).trans (Nat.add_le_add_left ih _)

private theorem polynomial_size_monomial_le_1 {α : Type} (m : α →₀ ℕ) (x : ℤ) :
    iterated_polynomial_size (MvPolynomial.monomial m x) ≤ x.natAbs := by
  classical
  unfold iterated_polynomial_size
  rw [MvPolynomial.support_monomial]
  split_ifs with hx
  · simp
  · simp

private theorem exponent_le_total_degree {α : Type} (m : α →₀ ℕ) (k : α) : m k ≤ m.sum fun _ e => e := by
  by_cases hk : k ∈ m.support
  · exact Finset.single_le_sum (f := fun i => m i) (fun i _ => Nat.zero_le _) hk
  · rw [Finsupp.notMem_support_iff.mp hk]
    exact Nat.zero_le _

theorem bounded_pderiv_3 {α : Type} {b : ℕ} {P : MvPolynomial α ℤ} (hP : Bounded_1 b P) (k : α) :
    Bounded_1 (2 * b) (MvPolynomial.pderiv k P) := by
  classical
  have hsplit : MvPolynomial.pderiv k P = ∑ m ∈ P.support,
      MvPolynomial.monomial (m - Finsupp.single k 1) (P.coeff m * (m k : ℤ)) := by
    conv_lhs => rw [← P.support_sum_monomial_coeff]
    rw [map_sum]
    refine Finset.sum_congr rfl fun m _ => ?_
    rw [MvPolynomial.pderiv_monomial]
  rw [hsplit]
  refine ⟨?_, ?_⟩
  · refine (MvPolynomial.totalDegree_finsetSum _ _).trans (Finset.sup_le fun m hm => ?_)
    refine (MvPolynomial.totalDegree_monomial_le _ _).trans ?_
    have h1 : (m - Finsupp.single k 1).degree ≤ m.degree := Finsupp.degree_mono tsub_le_self
    have h2 := MvPolynomial.le_totalDegree hm
    have h3 : (m.sum fun _ e => e) = m.degree := rfl
    have h4 : ((m - Finsupp.single k 1).sum fun _ => id) = (m - Finsupp.single k 1).degree := rfl
    have := hP.1
    omega
  · show iterated_polynomial_size _ ≤ _
    have hP2 : iterated_polynomial_size P ≤ 2 ^ b := hP.2
    have hb : b ≤ 2 ^ b := (Nat.lt_two_pow_self).le
    calc iterated_polynomial_size (∑ m ∈ P.support, MvPolynomial.monomial (m - Finsupp.single k 1) (P.coeff m * (m k : ℤ)))
        ≤ ∑ m ∈ P.support, (P.coeff m).natAbs * b := by
          refine (polynomial_size_sum_le_1 _ _).trans (Finset.sum_le_sum fun m hm => ?_)
          refine (polynomial_size_monomial_le_1 _ _).trans ?_
          rw [Int.natAbs_mul, Int.natAbs_natCast]
          refine Nat.mul_le_mul_left _ ?_
          exact (exponent_le_total_degree m k).trans ((MvPolynomial.le_totalDegree hm).trans hP.1)
      _ = iterated_polynomial_size P * b := by rw [iterated_polynomial_size, Finset.sum_mul]
      _ ≤ 2 ^ b * 2 ^ b := Nat.mul_le_mul hP2 hb
      _ = 2 ^ (2 * b) := by rw [← pow_add, two_mul]

theorem coeff_map_pderiv {α : Type} (h : Polynomial (MvPolynomial α ℤ)) (k : α) (j : ℕ) :
    (h.sum fun n b => Polynomial.monomial n (MvPolynomial.pderiv k b)).coeff j =
      MvPolynomial.pderiv k (h.coeff j) := by
  classical
  rw [Polynomial.sum_def, finsetSum_coeff]
  simp only [coeff_monomial, Finset.sum_ite_eq', Polynomial.mem_support_iff]
  split_ifs with hj <;> simp_all

theorem sized_coeff_pderiv {α : Type} {d b : ℕ} {h : Polynomial (MvPolynomial α ℤ)} (hh : Sized_1 d b h) (k : α) :
    Sized_1 d (2 * b) (h.sum fun n b => Polynomial.monomial n (MvPolynomial.pderiv k b)) := by
  refine ⟨?_, fun j => by rw [coeff_map_pderiv]; exact bounded_pderiv_3 (hh.2 j) k⟩
  refine (natDegree_le_iff_coeff_eq_zero).2 fun j hj => ?_
  rw [coeff_map_pderiv, coeff_eq_zero_of_natDegree_lt (lt_of_le_of_lt hh.1 hj), map_zero]

variable {γ σ π : Type} [Fintype γ] {s r : ℕ} (𝒮 : MonicPolynomialSystem γ s (σ ⊕ Fin r)) {emb : γ → π}

omit [Fintype γ] in
theorem sized_lift (h_loc_6245 : Function.Injective emb) {d b : ℕ} {h : Polynomial (MvPolynomial (γ ⊕ Fin s) ℤ)}
    (hh : Sized_1 d b h) : Sized_1 d b (lift (s := s) emb h) :=
  ⟨(natDegree_map_le).trans hh.1, fun j => by
    rw [lift, coeff_map]
    exact bounded_rename_of_injective_1 (h_loc_6245.sumMap Function.injective_id) (hh.2 j)⟩

theorem sized_derivative_bound (h_loc_6245 : Function.Injective emb) {g d : ℕ} {Z : γ ⊕ Fin s → MvPolynomial (π ⊕ Fin s) ℤ}
    (int_109 : ∀ k, Bounded_1 g (Z k)) {h : Polynomial (MvPolynomial (γ ⊕ Fin s) ℤ)} (hh : Sized_1 d g h) :
    Sized_1 d (3 * g + 1 + (Fintype.card γ + s)) (substitute_polynomial_coefficients emb Z h) := by
  have h_loc_5629 : ∀ k ∈ (Finset.univ : Finset (γ ⊕ Fin s)), Sized_1 d (3 * g + 1)
      (C (Z k) * lift emb (h.sum fun n b => Polynomial.monomial n (MvPolynomial.pderiv k b))) := by
    intro k _
    exact sized_mono (sized_mul (sized_const (int_109 k)) (sized_lift h_loc_6245 (sized_coeff_pderiv hh k))) (by omega) (by omega)
  have := sized_sum_univ _ _ h_loc_5629
  rwa [Finset.card_univ, Fintype.card_sum, Fintype.card_fin] at this

theorem sized_of_injective_embedding (h_loc_6245 : Function.Injective emb) {g : ℕ} {Z : γ ⊕ Fin s → MvPolynomial (π ⊕ Fin s) ℤ}
    (int_109 : ∀ k, Bounded_1 g (Z k)) (hW : Sized_1 g g 𝒮.W) (hB : Sized_1 g g 𝒮.B) (l : σ ⊕ Fin r)
    (hA : Sized_1 g g (𝒮.A l)) : Sized_1 (3 * g) (9 * g + 5 + (Fintype.card γ + s)) (substitution_coordinate_polynomial 𝒮 emb Z l) := by
  have hS : ∀ h : Polynomial (MvPolynomial (γ ⊕ Fin s) ℤ), Sized_1 g g h →
      Sized_1 (2 * g) (6 * g + 3 + (Fintype.card γ + s)) (substitute_coefficients_1 𝒮 emb Z h) := by
    intro h hh
    have h1 := sized_mul (sized_derivative_bound h_loc_6245 int_109 hh) (sized_lift h_loc_6245 (sized_derivative hW))
    have h2 := sized_mul (sized_lift h_loc_6245 (sized_derivative hh)) (sized_derivative_bound h_loc_6245 int_109 hW)
    have h_loc_21736 : Sized_1 (2 * g) (6 * g + 2 + (Fintype.card γ + s)) _ := sized_mono h1 (by omega) (by omega)
    have h2' : Sized_1 (2 * g) (6 * g + 2 + (Fintype.card γ + s)) _ := sized_mono h2 (by omega) (by omega)
    exact sized_mono (sized_sub h_loc_21736 h2') le_rfl (by omega)
  have h1 := sized_mul (hS _ hA) (sized_lift h_loc_6245 hB)
  have h2 := sized_mul (hS _ hB) (sized_lift h_loc_6245 hA)
  have h_loc_21736 : Sized_1 (3 * g) (9 * g + 4 + (Fintype.card γ + s)) _ := sized_mono h1 (by omega) (by omega)
  have h2' : Sized_1 (3 * g) (9 * g + 4 + (Fintype.card γ + s)) _ := sized_mono h2 (by omega) (by omega)
  exact sized_mono (sized_sub h_loc_21736 h2') le_rfl (by omega)

end CommonModulusApproximation_1

end w_arith.Variants_1.PrimeFamilyCompatibility.RelatedMatrixImages.rational_shadow_condition
