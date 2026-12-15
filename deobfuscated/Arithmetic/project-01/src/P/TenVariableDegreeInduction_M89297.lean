import P.GaloisEquivariantOrbitData_M98976
import P.EvalWeightedHomogeneousScale_M94554
import P.EtaleSolution_M10272
import P.ExistsSubquotientOrderHom_M74613
import P.MemRangeOfFixedByAut_M77424

set_option linter.unusedSectionVars false
namespace is_dependent_over_set

open MvPolynomial int_106
variable {α β J κ : Type} [Finite J] [Finite κ] {ι : J → Type} [∀ j, Finite (ι j)]
namespace Pol_102

variable {A B Ω σ M : Type}

end Pol_102

open Pol_102

theorem EquivariantRadialContraction.congr {A Ω : Type} [CommRing A] [Field Ω] {e : A →+* Ω} {x : α → ∀ j, ι j → Ω}
    {y : α → κ → Ω} (h : EquivariantRadialContraction e x y) {x' : β → ∀ j, ι j → Ω} {y' : β → κ → Ω}
    (k : ∀ b, ∃ a, (∀ j, ∃ c : Ω, c ≠ 0 ∧ x' b j = c • x a j) ∧ ∃ c : Ω, y a = c • y' b) :
    EquivariantRadialContraction e x' y' := by
  intro b₀
  choose a h1 h2 using k
  choose c c0 hc using h1
  obtain ⟨p, d, p1, p2, projection_eq_of_bracket_eq_zero⟩ := h (a b₀)
  refine ⟨p, d, p1, fun e => p2 (funext fun i => ?_), fun b => ?_⟩
  · exact (mul_eq_zero.1 ((eval_weighted_homogeneous_scale _ (p1 i) (hc b₀)).symm.trans (congrFun e i))).resolve_left
      (ord_106 d (c0 b₀))
  · obtain ⟨u, hu⟩ := projection_eq_of_bracket_eq_zero (a b)
    obtain ⟨v, wed_100⟩ := h2 b
    refine ⟨(d.prod fun j n => c b j ^ n) * (u * v), funext fun i => ?_⟩
    rw [eval_weighted_homogeneous_scale _ (p1 i) (hc b), congrFun hu i, wed_100]
    simp [mul_assoc]

theorem EquivariantRadialContraction.ten_variable_degree_induction (k : Equ_100) {x : α → ∀ j, ι j → Alg_100} {y : α → κ → Alg_100}
    (h : EquivariantRadialContraction (RingHom.id Alg_100) x y) (hg : ∀ (g : compatible_group_actions k) a, ∃ b,
      (∀ j, ∃ c : Alg_100, c ≠ 0 ∧ (fun i => g.1 (x b j i)) = c • x a j) ∧
        ∃ c : Alg_100, (fun i => g.1 (y b i)) = c • y a) : EquivariantRadialContraction (algebraMap k Alg_100) x y := by
  classical
  intro a₀
  obtain ⟨p, d, p1, p2, projection_eq_of_bracket_eq_zero⟩ := h a₀
  have := Fintype.ofFinite κ
  obtain ⟨L, _, r, h₁, h₂⟩ := LocalFieldValuations.exists_subquotient_order_hom (Finset.univ.biUnion fun i => (p i).coeffs)
  have m : ∀ i m, (p i).coeff m ∈ L := fun i m => by
    by_cases e : (p i).coeff m = 0
    · rw [e]; exact zero_mem _
    · exact h₁ _ (Finset.mem_biUnion.2 ⟨i, Finset.mem_univ _,
        coeff_mem_coeffs m e⟩)
  let I := (r.comp (compatible_group_actions k).subtype).range
  have := Fintype.ofFinite I
  choose s hs using fun q : I => q.2
  have e1 : ∀ q (z : L), (s q).1 z = q.1 z := fun q z => by rw [← hs q]; exact (h₂ _ z).symm
  have tr : ∀ z : L, ∑ q : I, (q.1 z : Alg_100) ∈ k := fun z => mv_polynomial_differential_condition.mem_range_of_fixed_by_aut_1 k fun g => by
    rw [map_sum]
    exact Fintype.sum_equiv (Equiv.mulLeft ⟨r g.1, g, rfl⟩) _ _ fun q => (h₂ _ _).symm
  let V : I → α → κ → Alg_100 := fun q a i =>
    eval₂ ((s q).1 : Alg_100 →+* Alg_100) (fun t => x a t.1 t.2) (p i)
  have key : ∀ (t : L) a i, eval₂ (algebraMap k Alg_100) (fun t => x a t.1 t.2)
      (eval_two_relation_of_algebraic_coefficients (fun z => if h : z ∈ L then (⟨_, tr (t * ⟨z, h⟩)⟩ : k) else 0) (p i)) =
      ∑ q : I, V q a i * q.1 t := fun t a i => by
    rw [eval_map_eq_sum_support]
    simp only [V, eval₂_eq, dif_pos (m i _), Finset.sum_mul]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun n _ => ?_
    change (∑ q : I, _) * _ = _
    rw [Finset.sum_mul]
    refine Finset.sum_congr rfl fun q _ => ?_
    rw [map_mul, IntermediateField.coe_mul, ← e1 q ⟨_, m i n⟩]
    change _ = (s q).1 _ * _ * _
    ring
  obtain ⟨i, hi⟩ := Function.ne_iff.1 p2
  obtain ⟨t, ht⟩ : ∃ t : L, ∑ q : I, V q a₀ i * q.1 t ≠ 0 := by
    by_contra! H
    let χ : I → L →* Alg_100 := fun q => (L.val : L →* Alg_100).comp (q.1 : L →* L)
    have inj : Function.Injective χ := fun q q' e => Subtype.ext (AlgEquiv.ext fun z =>
      Subtype.ext (DFunLike.congr_fun e z))
    refine hi (Eq.trans ?_ (Fintype.linearIndependent_iff.1
      ((linearIndependent_monoidHom L Alg_100).comp χ inj) (fun q => V q a₀ i)
      (funext fun z => by simpa [χ] using H z) 1))
    simp only [V, eval₂_eq]
    exact Finset.sum_congr rfl fun n _ => congrArg (· * _) (e1 1 ⟨_, m i n⟩).symm
  have law : ∀ q a, ∃ c : Alg_100, V q a = c • y a := fun q a => by
    obtain ⟨b, h1, v, wed_100⟩ := hg (s q) a
    choose c c0 hc using h1
    obtain ⟨u, hu⟩ := projection_eq_of_bracket_eq_zero b
    refine ⟨(d.prod fun j n => c j ^ n)⁻¹ * ((s q).1 u * v), funext fun i => ?_⟩
    have e2 := eval₂_comp_left ((s q).1 : Alg_100 →+* Alg_100) (RingHom.id Alg_100) (fun t => x b t.1 t.2) (p i)
    have spe_100 := eval_weighted_homogeneous_scale ((s q).1 : Alg_100 →+* Alg_100) (p1 i) hc
    rw [congrFun hu i, RingHom.comp_id, Pi.smul_apply, smul_eq_mul, map_mul] at e2
    rw [Pi.smul_apply, smul_eq_mul, mul_assoc, eq_inv_mul_iff_mul_eq₀ (ord_106 d c0), mul_assoc]
    exact (e2.trans spe_100).symm.trans (congrArg _ (congrFun wed_100 i))
  refine ⟨fun i => eval_two_relation_of_algebraic_coefficients _ (p i), d, fun i => weighted_homogeneous_map_coeff _ (p1 i),
    fun e => ht ((key t a₀ i).symm.trans (congrFun e i)), fun a => ?_⟩
  choose c hc using fun q => law q a
  refine ⟨∑ q : I, c q * q.1 t, funext fun i => ?_⟩
  rw [key, Pi.smul_apply, smul_eq_mul, Finset.sum_mul]
  refine Finset.sum_congr rfl fun q _ => ?_
  rw [hc, Pi.smul_apply, smul_eq_mul, mul_right_comm]

end is_dependent_over_set
