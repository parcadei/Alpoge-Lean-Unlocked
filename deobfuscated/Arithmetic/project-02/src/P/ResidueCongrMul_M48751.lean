module
public import P.FiniteIndexData_M81242
public import P.CoefficientHeightMonomialLe_M28704

@[expose] public section

noncomputable section
namespace w_arith.V.number_field_polynomial_2
open MvPolynomial Matrix
open w_arith.exists_symplectic_action_with_shift.IntegralPolynomialModel_1 (projective_point_field_condition intermediate_field_integrality_2 coefficient_height)
open Fintype (card)

theorem polynomial_size_bounds_mono_2 {L L' : ℕ} (h : L ≤ L') : size L ≤ size L' :=
  Nat.pow_le_pow_right (by norm_num) (Nat.pow_le_pow_right (by norm_num) h)

theorem size_pos_1 (L : ℕ) : 0 < size L := by unfold size; positivity

theorem two_le_twice_floor_exp_add_one (L : ℕ) : 2 ≤ size L := by
  unfold size
  calc 2 = 2 ^ 1 := by norm_num
    _ ≤ 2 ^ 2 ^ L := Nat.pow_le_pow_right (by norm_num) Nat.one_le_two_pow

theorem double_exp_le_size {a L : ℕ} (h : a ≤ L) : 2 ^ 2 ^ a ≤ size L := polynomial_size_bounds_mono_2 h

theorem le_two_pow_of_le {n a : ℕ} (h : n ≤ a) : n ≤ 2 ^ a := h.trans Nat.lt_two_pow_self.le

theorem one_add_sum_pos_and_ge (L : ℕ) : L ≤ size L :=
  (le_two_pow_of_le le_rfl).trans (le_two_pow_of_le le_rfl)

@[simp] theorem genus_bound_zero (a : ℕ) : submodule_dimension_bound_of_span a 0 = 1 := by simp [submodule_dimension_bound_of_span]

theorem genus_bound_of_span_succ (a k : ℕ) : submodule_dimension_bound_of_span a (k + 1) = 1000 * (a + 1) * submodule_dimension_bound_of_span a k := by
  simp only [submodule_dimension_bound_of_span, pow_succ]; ring

theorem genus_bound_add (a k k' : ℕ) : submodule_dimension_bound_of_span a (k + k') = submodule_dimension_bound_of_span a k * submodule_dimension_bound_of_span a k' := by
  simp only [submodule_dimension_bound_of_span, pow_add]

theorem genus_bound_pos (a k : ℕ) : 0 < submodule_dimension_bound_of_span a k := by unfold submodule_dimension_bound_of_span; positivity

theorem genus_bound_mono (a : ℕ) {k k' : ℕ} (h : k ≤ k') : submodule_dimension_bound_of_span a k ≤ submodule_dimension_bound_of_span a k' :=
  Nat.pow_le_pow_right (by omega) h

theorem genus_bound_monotone_1 {a a' : ℕ} (k : ℕ) (h : a ≤ a') : submodule_dimension_bound_of_span a k ≤ submodule_dimension_bound_of_span a' k :=
  Nat.pow_le_pow_left (by omega) k

theorem genus_bound_mono_1 {a a' k k' : ℕ} (ha : a ≤ a') (hk : k ≤ k') : submodule_dimension_bound_of_span a k ≤ submodule_dimension_bound_of_span a' k' :=
  (genus_bound_monotone_1 k ha).trans (genus_bound_mono a' hk)

theorem lt_genus_bound_one (a : ℕ) : a < submodule_dimension_bound_of_span a 1 := by simp [submodule_dimension_bound_of_span]; omega

theorem lt_genus_bound {a k : ℕ} (hk : 0 < k) : a < submodule_dimension_bound_of_span a k :=
  (lt_genus_bound_one a).trans_le (genus_bound_mono a hk)

theorem twice_genus_bound_le_succ (a k : ℕ) : 2 * submodule_dimension_bound_of_span a k ≤ submodule_dimension_bound_of_span a (k + 1) := by
  rw [genus_bound_of_span_succ]; exact Nat.mul_le_mul_right _ (by omega)

theorem projective_point_field_condition_mono_1 {X X' b b' : ℕ} {σ : Type} {P : MvPolynomial σ ℤ} (hX : 1 ≤ X) (h_loc_12064 : X ≤ X')
    (hb : b ≤ b') (h : projective_point_field_condition X b P) : projective_point_field_condition X' b' P :=
  ⟨h.1.trans hb, h.2.trans ((Nat.pow_le_pow_right hX hb).trans (Nat.pow_le_pow_left h_loc_12064 _))⟩

theorem sized_mono {X X' L L' : ℕ} {σ K : Type} [CommRing K] {y : σ → K} {f : K} (hX : 1 ≤ X)
    (h_loc_12064 : X ≤ X') (hL : L ≤ L') (h : Sized_1 X L y f) : Sized_1 X' L' y f := by
  obtain ⟨P, hP, hs, he⟩ := h
  exact ⟨P, hP, projective_point_field_condition_mono_1 hX h_loc_12064 (polynomial_size_bounds_mono_2 hL) hs, he⟩

theorem projective_condition_variable {σ : Type} {N : ℕ} (hN : 1 ≤ N) (i : σ) :
    projective_point_field_condition N 1 (MvPolynomial.X i : MvPolynomial σ ℤ) := by
  refine ⟨by simp [totalDegree_X], ?_⟩
  rw [show (MvPolynomial.X i : MvPolynomial σ ℤ) = monomial (Finsupp.single i 1) 1 from rfl,
    w_arith.exists_symplectic_action_with_shift.IntegralPolynomialModel_1.PolynomialSpecialization_2.coefficient_height_monomial_le]
  simpa using hN

theorem projective_condition_int_constant {σ : Type} {N b : ℕ} (hb : 1 ≤ b) (n : ℤ) (hn : n.natAbs ≤ N) :
    projective_point_field_condition N b (C n : MvPolynomial σ ℤ) := by
  refine ⟨by rw [totalDegree_C]; exact Nat.zero_le _, ?_⟩
  rw [show (C n : MvPolynomial σ ℤ) = monomial 0 n from rfl,
    w_arith.exists_symplectic_action_with_shift.IntegralPolynomialModel_1.PolynomialSpecialization_2.coefficient_height_monomial_le]
  exact hn.trans (by simpa using Nat.le_self_pow (by omega) N)

section Point
variable {K F : Type} [Field K] [Field F] (z : w_arith.V.FieldValuedPoint K F)

theorem val_eq_hom (y : z.A) : z.val y = z.φ y := by
  unfold w_arith.V.FieldValuedPoint.val; simp [y.2]

theorem has_value_at_add {x y : K} (hx : x ∈ z.A) (hy : y ∈ z.A) : z.val (x + y) = z.val x + z.val y := by
  have := val_eq_hom z (⟨x, hx⟩ + ⟨y, hy⟩)
  rw [map_add, ← val_eq_hom z ⟨x, hx⟩, ← val_eq_hom z ⟨y, hy⟩] at this
  exact this

theorem residue_congr_mul {x y : K} (hx : x ∈ z.A) (hy : y ∈ z.A) : z.val (x * y) = z.val x * z.val y := by
  have := val_eq_hom z (⟨x, hx⟩ * ⟨y, hy⟩)
  rw [map_mul, ← val_eq_hom z ⟨x, hx⟩, ← val_eq_hom z ⟨y, hy⟩] at this
  exact this

theorem val_flip_signs {x : K} (hx : x ∈ z.A) : z.val (-x) = -z.val x := by
  have := val_eq_hom z (-⟨x, hx⟩)
  rw [map_neg, ← val_eq_hom z ⟨x, hx⟩] at this
  exact this

theorem val_sub_1 {x y : K} (hx : x ∈ z.A) (hy : y ∈ z.A) : z.val (x - y) = z.val x - z.val y := by
  rw [sub_eq_add_neg, has_value_at_add z hx (z.A.neg_mem hy), val_flip_signs z hy, sub_eq_add_neg]

theorem val_int_cast (n : ℤ) : z.val (n : K) = n := by
  have := val_eq_hom z (n : z.A)
  rw [map_intCast] at this
  exact this

theorem val_nat_cast (n : ℕ) : z.val (n : K) = n := by exact_mod_cast val_int_cast z n

theorem val_100 : z.val (1 : K) = 1 := by exact_mod_cast val_nat_cast z 1

theorem place_val_zero : z.val (0 : K) = 0 := by exact_mod_cast val_nat_cast z 0

theorem place_val_linear_combination {ι : Type} (s : Finset ι) (g : ι → K) (h : ∀ i ∈ s, g i ∈ z.A) :
    (∑ i ∈ s, g i) ∈ z.A ∧ z.val (∑ i ∈ s, g i) = ∑ i ∈ s, z.val (g i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using place_val_zero z
  | insert i s hi ih =>
    have hg : g i ∈ z.A := h i (Finset.mem_insert_self i s)
    obtain ⟨h1, h2⟩ := ih fun j hj => h j (Finset.mem_insert_of_mem hj)
    rw [Finset.sum_insert hi, Finset.sum_insert hi, has_value_at_add z hg h1, h2]
    exact ⟨z.A.add_mem hg h1, rfl⟩

theorem has_value_at_prod {ι : Type} (s : Finset ι) (g : ι → K) (h : ∀ i ∈ s, g i ∈ z.A) :
    (∏ i ∈ s, g i) ∈ z.A ∧ z.val (∏ i ∈ s, g i) = ∏ i ∈ s, z.val (g i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using val_100 z
  | insert i s hi ih =>
    have hg : g i ∈ z.A := h i (Finset.mem_insert_self i s)
    obtain ⟨h1, h2⟩ := ih fun j hj => h j (Finset.mem_insert_of_mem hj)
    rw [Finset.prod_insert hi, Finset.prod_insert hi, residue_congr_mul z hg h1, h2]
    exact ⟨z.A.mul_mem hg h1, rfl⟩

theorem place_aeval {ι : Type} (y : ι → K) (hy : ∀ i, y i ∈ z.A) (P : MvPolynomial ι ℤ) :
    aeval y P ∈ z.A ∧ z.val (aeval y P) = aeval (z.val ∘ y) P := by
  have e1 : aeval y P = ((aeval (fun i => (⟨y i, hy i⟩ : z.A)) P : z.A) : K) := by
    exact (MvPolynomial.comp_aeval_apply (fun i => (⟨y i, hy i⟩ : z.A))
      z.A.subtype.toIntAlgHom P).symm
  have e2 : z.val ∘ y = z.φ ∘ fun i => (⟨y i, hy i⟩ : z.A) := by
    funext i; exact val_eq_hom z ⟨y i, hy i⟩
  refine ⟨e1 ▸ Subtype.coe_prop _, ?_⟩
  rw [e1, val_eq_hom, e2]
  exact MvPolynomial.comp_aeval_apply _ z.φ.toIntAlgHom P

theorem det_mem_and_map_1 {μ : Type} [Fintype μ] [DecidableEq μ] (M : Matrix μ μ K) (h : ∀ i j, M i j ∈ z.A) :
    M.det ∈ z.A ∧ z.val M.det = (M.map z.val).det := by
  have e1 : M.det = ((Matrix.of fun i j => (⟨M i j, h i j⟩ : z.A)).det : K) := by
    exact ((RingHom.map_det z.A.subtype (Matrix.of fun i j => (⟨M i j, h i j⟩ : z.A))).trans
      (congrArg Matrix.det (Matrix.ext fun i j => rfl))).symm
  refine ⟨e1 ▸ Subtype.coe_prop _, ?_⟩
  rw [e1, val_eq_hom, RingHom.map_det]
  congr 1
  ext i j
  exact (val_eq_hom z ⟨M i j, h i j⟩).symm

end Point

namespace Germ
variable {F : Type} [Field F] (𝒢 : Germ F)

theorem equivariant_domain_map_mono_1 {X X' L L' : ℕ} {f : 𝒢.K} (hX : 1 ≤ X) (h_loc_12064 : X ≤ X') (hL : L ≤ L')
    (h : 𝒢.EquivariantDomainMap X L f) : 𝒢.EquivariantDomainMap X' L' f :=
  ⟨h.1, sized_mono hX h_loc_12064 hL h.2⟩

theorem independent_triple_mono {X X' L L' : ℕ} {κ : Type} {v : κ → Derivation ℚ 𝒢.K 𝒢.K} (hX : 1 ≤ X)
    (h_loc_12064 : X ≤ X') (hL : L ≤ L') (h : 𝒢.IndependentTriple X L v) : 𝒢.IndependentTriple X' L' v :=
  ⟨h.1, fun a i => 𝒢.equivariant_domain_map_mono_1 hX h_loc_12064 hL (h.2 a i)⟩

theorem derivation_family_bound_mono {X X' L L' : ℕ} {κ β : Type} [Fintype κ] [Fintype β]
    {v : κ → Derivation ℚ 𝒢.K 𝒢.K} {u : β → Derivation ℚ 𝒢.K 𝒢.K} (hX : 1 ≤ X) (h_loc_12064 : X ≤ X')
    (hL : L ≤ L') (h : 𝒢.derivation_family_bound X L v u) : 𝒢.derivation_family_bound X' L' v u :=
  ⟨𝒢.independent_triple_mono hX h_loc_12064 hL h.1, h.2⟩

theorem scale_separation_bounds_mono {a a' X X' L L' : ℕ} {ι : Type} [Fintype ι] {f : ι → 𝒢.K} (ha : a ≤ a')
    (hX : 1 ≤ X) (h_loc_12064 : X ≤ X') (hL : L ≤ L') (h : 𝒢.ScaleSeparationBounds a X L f) : 𝒢.ScaleSeparationBounds a' X' L' f :=
  ⟨h.1.trans ha, fun l => ⟨𝒢.equivariant_domain_map_mono_1 hX h_loc_12064 hL (h.2 l).1, (h.2 l).2⟩⟩

theorem arithmetic_scale_of_bound_le {a X L k k' : ℕ} (hk : k' ≤ k) (h : 𝒢.ArithmeticScaleConditions a X L k) : 𝒢.ArithmeticScaleConditions a X L k' := by
  refine ⟨h.1, h.2.1, h.2.2.1, fun H hH hs => h.2.2.2 H hH ?_⟩
  exact projective_point_field_condition_mono_1 (by have := h.2.2.1; omega) le_rfl
    (polynomial_size_bounds_mono_2 (Nat.add_le_add_left (genus_bound_mono a hk) L)) hs

theorem minor_linear_combination_3 {κ μ ι : Type} [Fintype μ] (P : Matrix κ μ 𝒢.K)
    (v : μ → Derivation ℚ 𝒢.K 𝒢.K) (f : ι → 𝒢.K) (hP : ∀ a b, P a b ∈ 𝒢.z.A)
    (wed_100 : ∀ b l, v b (f l) ∈ 𝒢.z.A) :
    𝒢.exists_complementary_rank_minor (fun a => ∑ b, P a b • v b) f = P.map 𝒢.z.val * 𝒢.exists_complementary_rank_minor v f := by
  ext a l
  simp only [exists_complementary_rank_minor, Matrix.of_apply, Matrix.mul_apply, Matrix.map_apply]
  rw [show (∑ b, P a b • v b) (f l) = ∑ b, P a b * v b (f l) by simp,
    (place_val_linear_combination 𝒢.z _ _ fun b _ => 𝒢.z.A.mul_mem (hP a b) (wed_100 b l)).2]
  exact Finset.sum_congr rfl fun b _ => residue_congr_mul 𝒢.z (hP a b) (wed_100 b l)

end Germ

theorem Germ.iterate_upper_bound_mono (𝒢 : Germ ℚ) {a a' X X' L L' : ℕ} {J : ℝ} {ι : Type} [Fintype ι]
    {f : ι → 𝒢.K} (ha : a ≤ a') (hX : 1 ≤ X) (h_loc_12064 : X ≤ X') (hL : L ≤ L') (blo_104 : 0 ≤ J)
    (h : 𝒢.IterateUpperBound a X L J f) : 𝒢.IterateUpperBound a' X' L' J f :=
  ⟨𝒢.scale_separation_bounds_mono ha hX h_loc_12064 hL h.1, h.2.trans (by gcongr)⟩

theorem projective_condition_of_two {σ : Type} {N L : ℕ} (hN : 1 ≤ N) (P : MvPolynomial σ ℤ)
    (hP : projective_point_field_condition N 2 P) : projective_point_field_condition N (size L) P :=
  projective_point_field_condition_mono_1 hN le_rfl (two_le_twice_floor_exp_add_one L) hP

section h_arg_6098
variable {F : Type} [Field F] (𝒢 : Germ F) {a X L : ℕ}
  (exists_mvpolynomial_of_bivariate : ∀ (ι : Type) [Fintype ι] (y : ι → 𝒢.K) (P : MvPolynomial ι ℤ), 𝒢.s ≤ a → a ≤ L → 2 ≤ X →
    card ι ≤ 2 ^ a → (∀ l, 𝒢.EquivariantDomainMap X L (y l)) → projective_point_field_condition X (size L) P →
      𝒢.EquivariantDomainMap X (L + submodule_dimension_bound_of_span a 1) (aeval y P))
include exists_mvpolynomial_of_bivariate

theorem equivariant_domain_closed_under_addition (hs : 𝒢.s ≤ a) (ha : 0 < a) (h_ne_zero_72 : a ≤ L) (hX : 2 ≤ X) {f g : 𝒢.K}
    (hf : 𝒢.EquivariantDomainMap X L f) (hg : 𝒢.EquivariantDomainMap X L g) : 𝒢.EquivariantDomainMap X (L + submodule_dimension_bound_of_span a 1) (f + g) := by
  have hS := w_arith.exists_symplectic_action_with_shift.IntegralPolynomialModel_1.intermediate_field_integrality_holds_1
  have h := exists_mvpolynomial_of_bivariate (Fin 2) ![f, g] (MvPolynomial.X 0 + MvPolynomial.X 1) hs h_ne_zero_72 hX
    (by rw [Fintype.card_fin]; simpa using Nat.pow_le_pow_right (show 0 < 2 by norm_num) ha)
    (fun l => by fin_cases l <;> simpa) (projective_condition_of_two (by omega) _
      ((hS (Fin 2) X 1 1 _ _ hX).2.2.1 (projective_condition_variable (by omega) 0) (projective_condition_variable (by omega) 1)))
  simpa using h

theorem domain_mul (hs : 𝒢.s ≤ a) (ha : 0 < a) (h_ne_zero_72 : a ≤ L) (hX : 2 ≤ X) {f g : 𝒢.K}
    (hf : 𝒢.EquivariantDomainMap X L f) (hg : 𝒢.EquivariantDomainMap X L g) : 𝒢.EquivariantDomainMap X (L + submodule_dimension_bound_of_span a 1) (f * g) := by
  have hS := w_arith.exists_symplectic_action_with_shift.IntegralPolynomialModel_1.intermediate_field_integrality_holds_1
  have h := exists_mvpolynomial_of_bivariate (Fin 2) ![f, g] (MvPolynomial.X 0 * MvPolynomial.X 1) hs h_ne_zero_72 hX
    (by rw [Fintype.card_fin]; simpa using Nat.pow_le_pow_right (show 0 < 2 by norm_num) ha)
    (fun l => by fin_cases l <;> simpa) (projective_condition_of_two (by omega) _
      ((hS (Fin 2) X 1 1 _ _ hX).2.2.2.1 (projective_condition_variable (by omega) 0) (projective_condition_variable (by omega) 1)))
  simpa using h

theorem equivariant_domain_map_neg (hs : 𝒢.s ≤ a) (h_ne_zero_72 : a ≤ L) (hX : 2 ≤ X) {f : 𝒢.K} (hf : 𝒢.EquivariantDomainMap X L f) :
    𝒢.EquivariantDomainMap X (L + submodule_dimension_bound_of_span a 1) (-f) := by
  have hS := w_arith.exists_symplectic_action_with_shift.IntegralPolynomialModel_1.intermediate_field_integrality_holds_1
  have h := exists_mvpolynomial_of_bivariate (Fin 1) ![f] (-MvPolynomial.X 0) hs h_ne_zero_72 hX
    (by rw [Fintype.card_fin]; exact Nat.one_le_two_pow)
    (fun l => by fin_cases l; simpa)
    (projective_point_field_condition_mono_1 (by omega) le_rfl (by have := two_le_twice_floor_exp_add_one L; omega)
      ((hS (Fin 1) X 1 1 (MvPolynomial.X 0) 0 hX).2.1 (projective_condition_variable (by omega) 0)))
  simpa using h

theorem equivariant_domain_sub (hs : 𝒢.s ≤ a) (ha : 0 < a) (h_ne_zero_72 : a ≤ L) (hX : 2 ≤ X) {f g : 𝒢.K}
    (hf : 𝒢.EquivariantDomainMap X L f) (hg : 𝒢.EquivariantDomainMap X L g) : 𝒢.EquivariantDomainMap X (L + submodule_dimension_bound_of_span a 1) (f - g) := by
  have hS := w_arith.exists_symplectic_action_with_shift.IntegralPolynomialModel_1.intermediate_field_integrality_holds_1
  have h := exists_mvpolynomial_of_bivariate (Fin 2) ![f, g] (MvPolynomial.X 0 + -MvPolynomial.X 1) hs h_ne_zero_72 hX
    (by rw [Fintype.card_fin]; simpa using Nat.pow_le_pow_right (show 0 < 2 by norm_num) ha)
    (fun l => by fin_cases l <;> simpa) (projective_condition_of_two (by omega) _
      ((hS (Fin 2) X 1 1 _ _ hX).2.2.1 (projective_condition_variable (by omega) 0)
        ((hS (Fin 2) X 1 1 (MvPolynomial.X 1) 0 hX).2.1 (projective_condition_variable (by omega) 1))))
  simpa [sub_eq_add_neg] using h

end h_arg_6098

end w_arith.V.number_field_polynomial_2
