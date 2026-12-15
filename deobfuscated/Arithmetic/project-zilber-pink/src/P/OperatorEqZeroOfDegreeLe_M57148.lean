import Mathlib
import P.InvariantSiegelFamily_M82902

set_option autoImplicit false
noncomputable section
namespace finite_scale_index.IntegralValuations
open Matrix finite_scale_index.valuation_polynomial_data_1 finite_scale_index.valuation_polynomial_data_1.CompatibleLevelOperators

section augmented_atlas_filtration
variable (T : CompatibleLevelOperators)

theorem eq_zero_of_eval_eq_zero_4 (f : T.R) (h : ∀ x, T.ev x f = 0) : f = 0 := by
  by_contra hf
  have h1 : LinearIndepOn Alg_100 id ({f} : Set T.R) := (linearIndepOn_singleton_iff Alg_100).2 hf
  have h2 := T.ind {f} h1
  have h3 := (linearIndepOn_singleton_iff ℂ).1 h2
  apply h3
  funext x
  exact h x

theorem term_eq_zero_of_range_sum_zero (g : ℕ → T.R) (L : ℕ) (hg : ∀ j, T.ideal_tuple_condition j (g j))
    (hs : ∑ j ∈ Finset.range L, g j = 0) (j : ℕ) (hj : j < L) : g j = 0 := by
  apply eq_zero_of_eval_eq_zero_4
  intro x
  let P : Polynomial ℂ := ∑ i ∈ Finset.range L, Polynomial.C (T.ev x (g i)) * Polynomial.X ^ i
  have scaled_root_bound : ∀ s : ℂ, s ≠ 0 → P.eval s = 0 := by
    intro s hs0
    have e : ∀ i, T.ev (Units.mk0 s hs0 • x) (g i) = s ^ i * T.ev x (g i) := fun i => hg i _ x
    have h0 : T.ev (Units.mk0 s hs0 • x) (∑ i ∈ Finset.range L, g i) = 0 := by rw [hs, map_zero]
    rw [map_sum] at h0
    simp only [e] at h0
    simp only [P, Polynomial.eval_finset_sum, Polynomial.eval_mul, Polynomial.eval_C,
      Polynomial.eval_pow, Polynomial.eval_X]
    rw [← h0]
    exact Finset.sum_congr rfl (fun i _ => mul_comm _ _)
  have hP : P = 0 := by
    apply Polynomial.eq_zero_of_infinite_isRoot
    apply Set.Infinite.mono _ (Set.finite_singleton (0 : ℂ)).infinite_compl
    intro s hs
    exact scaled_root_bound s hs
  have hc := congrArg (fun q => Polynomial.coeff q j) hP
  simp only [P, Polynomial.finset_sum_coeff, Polynomial.coeff_C_mul_X_pow, Polynomial.coeff_zero] at hc
  simpa [Finset.sum_ite_eq, hj] using hc

theorem zero_mem_ideal_tuple (j : ℕ) : T.ideal_tuple_condition j 0 := fun s x => by simp

theorem ideal_tuple_add_2 {j : ℕ} {f g : T.R} (hf : T.ideal_tuple_condition j f) (hg : T.ideal_tuple_condition j g) : T.ideal_tuple_condition j (f + g) :=
  fun s x => by
    have h1 : T.ev (s • x) f = s.1 ^ j * T.ev x f := hf s x
    have h2 : T.ev (s • x) g = s.1 ^ j * T.ev x g := hg s x
    show T.ev (s • x) (f + g) = s.1 ^ j * T.ev x (f + g)
    rw [map_add, map_add, h1, h2]; ring

theorem ideal_tuple_neg_2 {j : ℕ} {f : T.R} (hf : T.ideal_tuple_condition j f) : T.ideal_tuple_condition j (-f) :=
  fun s x => by
    have h1 : T.ev (s • x) f = s.1 ^ j * T.ev x f := hf s x
    show T.ev (s • x) (-f) = s.1 ^ j * T.ev x (-f)
    rw [map_neg, map_neg, h1]; ring

theorem ideal_tuple_sub {j : ℕ} {f g : T.R} (hf : T.ideal_tuple_condition j f) (hg : T.ideal_tuple_condition j g) : T.ideal_tuple_condition j (f - g) := by
  rw [sub_eq_add_neg]; exact ideal_tuple_add_2 T hf (ideal_tuple_neg_2 T hg)

theorem ideal_tuple_mul {j l : ℕ} {f g : T.R} (hf : T.ideal_tuple_condition j f) (hg : T.ideal_tuple_condition l g) : T.ideal_tuple_condition (j + l) (f * g) :=
  fun s x => by
    have h1 : T.ev (s • x) f = s.1 ^ j * T.ev x f := hf s x
    have h2 : T.ev (s • x) g = s.1 ^ l * T.ev x g := hg s x
    show T.ev (s • x) (f * g) = s.1 ^ (j + l) * T.ev x (f * g)
    rw [map_mul, map_mul, h1, h2]; ring

theorem ideal_tuple_one_3 : T.ideal_tuple_condition 0 1 := fun s x => by simp

theorem ideal_tuple_algebraic_scalar (b : Alg_100) : T.ideal_tuple_condition 0 (algebraMap Alg_100 T.R b) := fun s x => by simp

noncomputable def element_degree (f : T.R) : ℕ := Classical.choose (T.transfer_invariant_valuation_predicate f)
noncomputable def graded_components (f : T.R) : ℕ → T.R := Classical.choose (Classical.choose_spec (T.transfer_invariant_valuation_predicate f))
noncomputable def indexed_ring_operator (j : ℕ) (f : T.R) : T.R := if j < element_degree T f then graded_components T f j else 0

theorem ideal_tuple_component (f : T.R) (j : ℕ) : T.ideal_tuple_condition j (graded_components T f j) :=
  (Classical.choose_spec (Classical.choose_spec (T.transfer_invariant_valuation_predicate f))).1 j

theorem sum_components_eq_self (f : T.R) : f = ∑ j ∈ Finset.range (element_degree T f), graded_components T f j :=
  (Classical.choose_spec (Classical.choose_spec (T.transfer_invariant_valuation_predicate f))).2

theorem indexed_operator_ideal_condition (j : ℕ) (f : T.R) : T.ideal_tuple_condition j (indexed_ring_operator T j f) := by
  unfold indexed_ring_operator; split_ifs
  · exact ideal_tuple_component T f j
  · exact zero_mem_ideal_tuple T j

theorem operator_eq_zero_of_degree_le (j : ℕ) (f : T.R) (h : element_degree T f ≤ j) : indexed_ring_operator T j f = 0 := by
  unfold indexed_ring_operator; rw [if_neg (by omega)]

theorem sum_range_eq_of_tail_zero_2 (u : ℕ → T.R) (n L : ℕ) (four_mul_sq_le_size : n ≤ L) (hu : ∀ j, n ≤ j → u j = 0) :
    ∑ j ∈ Finset.range L, u j = ∑ j ∈ Finset.range n, u j := by
  symm
  apply Finset.sum_subset (Finset.range_subset_range.2 four_mul_sq_le_size)
  intro j _ hj
  exact hu j (by simpa using hj)

theorem eq_sum_indexed_components (f : T.R) : f = ∑ j ∈ Finset.range (element_degree T f), indexed_ring_operator T j f := by
  conv_lhs => rw [sum_components_eq_self T f]
  refine Finset.sum_congr rfl (fun j hj => ?_)
  unfold indexed_ring_operator; rw [if_pos (Finset.mem_range.1 hj)]

theorem indexed_operator_eq_of_decomposition (f : T.R) (h : ℕ → T.R) (M : ℕ) (hh : ∀ j, T.ideal_tuple_condition j (h j))
    (hM : ∀ j, M ≤ j → h j = 0) (hf : f = ∑ j ∈ Finset.range M, h j) (j : ℕ) :
    indexed_ring_operator T j f = h j := by
  by_cases hj : j < element_degree T f + M
  · have hs : ∑ i ∈ Finset.range (element_degree T f + M), (indexed_ring_operator T i f - h i) = 0 := by
      rw [Finset.sum_sub_distrib,
        sum_range_eq_of_tail_zero_2 T _ (element_degree T f) _ (by omega) (fun i hi => operator_eq_zero_of_degree_le T i f hi),
        sum_range_eq_of_tail_zero_2 T _ M _ (by omega) hM, ← eq_sum_indexed_components T f, ← hf, sub_self]
    exact sub_eq_zero.1 (term_eq_zero_of_range_sum_zero T (fun i => indexed_ring_operator T i f - h i) _
      (fun i => ideal_tuple_sub T (indexed_operator_ideal_condition T i f) (hh i)) hs j hj)
  · rw [operator_eq_zero_of_degree_le T j f (by omega), hM j (by omega)]

theorem indexed_operator_homogeneous (d : ℕ) (e : T.R) (he : T.ideal_tuple_condition d e) (j : ℕ) :
    indexed_ring_operator T j e = if j = d then e else 0 := by
  refine indexed_operator_eq_of_decomposition T e (fun j => if j = d then e else 0) (d + 1) (fun j => ?_) (fun j hj => ?_) ?_ j
  · split_ifs with h
    · subst h; exact he
    · exact zero_mem_ideal_tuple T j
  · rw [if_neg (by omega)]
  · rw [Finset.sum_ite_eq' (Finset.range (d + 1)) d, if_pos (Finset.mem_range.2 (by omega))]

theorem indexed_operator_zero (j : ℕ) : indexed_ring_operator T j 0 = 0 := by
  rw [indexed_operator_homogeneous T 0 0 (zero_mem_ideal_tuple T 0) j]; split_ifs <;> rfl

theorem indexed_component_add (f g : T.R) (j : ℕ) : indexed_ring_operator T j (f + g) = indexed_ring_operator T j f + indexed_ring_operator T j g := by
  refine indexed_operator_eq_of_decomposition T (f + g) (fun j => indexed_ring_operator T j f + indexed_ring_operator T j g) (element_degree T f + element_degree T g)
    (fun j => ideal_tuple_add_2 T (indexed_operator_ideal_condition T j f) (indexed_operator_ideal_condition T j g)) (fun j hj => ?_) ?_ j
  · rw [operator_eq_zero_of_degree_le T j f (by omega), operator_eq_zero_of_degree_le T j g (by omega), add_zero]
  · rw [Finset.sum_add_distrib,
      sum_range_eq_of_tail_zero_2 T _ (element_degree T f) _ (by omega) (fun i hi => operator_eq_zero_of_degree_le T i f hi),
      sum_range_eq_of_tail_zero_2 T _ (element_degree T g) _ (by omega) (fun i hi => operator_eq_zero_of_degree_le T i g hi),
      ← eq_sum_indexed_components T f, ← eq_sum_indexed_components T g]

theorem indexed_ring_operator_neg (f : T.R) (j : ℕ) : indexed_ring_operator T j (-f) = -indexed_ring_operator T j f := by
  have h := indexed_component_add T f (-f) j
  rw [add_neg_cancel, indexed_operator_zero] at h
  exact (neg_eq_of_add_eq_zero_right h.symm).symm

theorem indexed_operator_sub (f g : T.R) (j : ℕ) : indexed_ring_operator T j (f - g) = indexed_ring_operator T j f - indexed_ring_operator T j g := by
  rw [sub_eq_add_neg, indexed_component_add, indexed_ring_operator_neg, ← sub_eq_add_neg]

theorem indexed_operator_mul_homogeneous (d : ℕ) (e : T.R) (he : T.ideal_tuple_condition d e) (f : T.R) (j : ℕ) :
    indexed_ring_operator T j (e * f) = if d ≤ j then e * indexed_ring_operator T (j - d) f else 0 := by
  refine indexed_operator_eq_of_decomposition T (e * f) (fun j => if d ≤ j then e * indexed_ring_operator T (j - d) f else 0)
    (d + element_degree T f) (fun j => ?_) (fun j hj => ?_) ?_ j
  · split_ifs with h
    · have := ideal_tuple_mul T he (indexed_operator_ideal_condition T (j - d) f)
      rwa [Nat.add_sub_cancel' h] at this
    · exact zero_mem_ideal_tuple T j
  · split_ifs with h
    · rw [operator_eq_zero_of_degree_le T (j - d) f (by omega), mul_zero]
    · rfl
  · rw [Finset.sum_range_add]
    have h1 : ∑ x ∈ Finset.range d, (if d ≤ x then e * indexed_ring_operator T (x - d) f else 0) = 0 :=
      Finset.sum_eq_zero (fun x hx => if_neg (by simp at hx; omega))
    have h2 : ∀ x, (if d ≤ d + x then e * indexed_ring_operator T (d + x - d) f else 0) = e * indexed_ring_operator T x f :=
      fun x => by rw [if_pos (by omega), Nat.add_sub_cancel_left]
    rw [h1, zero_add, Finset.sum_congr rfl (fun x _ => h2 x), ← Finset.mul_sum, ← eq_sum_indexed_components T f]

theorem indexed_operator_mem_closure (G : Set T.R) (hG : ∀ g ∈ G, ∃ d, T.ideal_tuple_condition d g) (f : T.R)
    (hf : f ∈ Subring.closure G) (j : ℕ) : indexed_ring_operator T j f ∈ Subring.closure G := by
  rw [Subring.mem_closure_iff] at hf
  revert j
  induction hf using AddSubgroup.closure_induction with
  | mem y hy =>
    induction hy using Submonoid.closure_induction_left with
    | one =>
      intro j
      rw [indexed_operator_homogeneous T 0 1 (ideal_tuple_one_3 T) j]
      split_ifs
      · exact one_mem _
      · exact zero_mem _
    | mul_left g hg y hy ih =>
      intro j
      obtain ⟨d, hd⟩ := hG g hg
      rw [indexed_operator_mul_homogeneous T d g hd y j]
      split_ifs
      · exact mul_mem (Subring.subset_closure hg) (ih (j - d))
      · exact zero_mem _
  | zero => intro j; rw [indexed_operator_zero]; exact zero_mem _
  | add x y hx hy ihx ihy => intro j; rw [indexed_component_add]; exact add_mem (ihx j) (ihy j)
  | neg x hx ih => intro j; rw [indexed_ring_operator_neg]; exact neg_mem (ih j)

end augmented_atlas_filtration

section tower_1
variable {T : CompatibleLevelOperators} (m : T.PadicComplexRealization) (V : ValuationSubring ℂ)

theorem indexed_component_mem_subalgebra (a : m.A V ⊤) (j : ℕ) : indexed_ring_operator T j a.1 ∈ m.A V ⊤ := by
  refine indexed_operator_mem_closure T ((T.algebraic_relation_of_cofinite_specializations V ⊤ : Set T.R) ∪ Set.range m.z) ?_ a.1 a.2 j
  rintro g (hg | ⟨i, rfl⟩)
  · obtain ⟨b, -, rfl⟩ := Subring.mem_map.1 hg
    exact ⟨0, ideal_tuple_algebraic_scalar T b⟩
  · exact ⟨1, m.map_zeta_ratio_inv_action i⟩

theorem exists_chart_operator_lift (w : m.A V ⊤) (hw : w ∈ m.map_aeval_eq_zero_of_ker_le V ⊤) (j : ℕ) :
    ∃ u ∈ m.map_aeval_eq_zero_of_ker_le V ⊤, u.1 = indexed_ring_operator T j w.1 := by
  suffices H : ∀ c : m.A V ⊤, ∀ j, ∃ u ∈ m.map_aeval_eq_zero_of_ker_le V ⊤, u.1 = indexed_ring_operator T j (c.1 * w.1) by
    simpa using H 1 j
  have hw' : w ∈ Submodule.span (m.A V ⊤)
      {a : m.A V ⊤ | ∃ b : Alg_100, V.valuation (b : ℂ) < 1 ∧ a.1 = algebraMap Alg_100 T.R b} := hw
  clear hw
  induction hw' using Submodule.span_induction with
  | mem x hx =>
    obtain ⟨b, hb, hxb⟩ := hx
    intro c j
    have hx' : x ∈ m.map_aeval_eq_zero_of_ker_le V ⊤ := Ideal.subset_span ⟨b, hb, hxb⟩
    refine ⟨⟨indexed_ring_operator T j c.1, indexed_component_mem_subalgebra m V c j⟩ * x, Ideal.mul_mem_left _ _ hx', ?_⟩
    rw [mul_comm c.1 x.1, hxb, indexed_operator_mul_homogeneous T 0 _ (ideal_tuple_algebraic_scalar T b), if_pos (Nat.zero_le _),
      Nat.sub_zero, ← hxb, mul_comm]
    rfl
  | zero => intro c j; exact ⟨0, zero_mem _, by simp [indexed_operator_zero]⟩
  | add x y hx hy ihx ihy =>
    intro c j
    obtain ⟨u₁, h₁, e₁⟩ := ihx c j
    obtain ⟨finite_index_system_data, h₂, e₂⟩ := ihy c j
    exact ⟨u₁ + finite_index_system_data, add_mem h₁ h₂, by simp only [AddMemClass.coe_add, mul_add, indexed_component_add, e₁, e₂]⟩
  | smul c' x hx ih =>
    intro c j
    obtain ⟨u, hu, e⟩ := ih (c * c') j
    exact ⟨u, hu, by rw [e]; simp only [smul_eq_mul, MulMemClass.coe_mul, mul_assoc]⟩

theorem exists_graded_quotient_lift {κ : Type} [Field κ] (r : m.A V ⊤ →+* κ) (hr : ReductionCompatible r) (d : ℕ) (D : m.A V ⊤)
    (hD : T.ideal_tuple_condition d D.1) (j : ℕ) (b : κ) (hb : bidegree_component_1 r j b) (c : m.A V ⊤) (hc : r D * b = r c) :
    ∃ a : m.A V ⊤, T.ideal_tuple_condition (d + j) a.1 ∧ r D * b = r a := by
  obtain ⟨d₀, a₁, a₂, h1, h2, h_loc_9568, hba⟩ := hb
  have hw : c * a₂ - D * a₁ ∈ m.map_aeval_eq_zero_of_ker_le V ⊤ := by
    rw [← hr.1]
    rw [map_sub, map_mul, map_mul, ← hc, ← hba]; ring
  obtain ⟨u, hu, h_loc_5603⟩ := exists_chart_operator_lift m V _ hw (d + j + d₀)
  refine ⟨⟨indexed_ring_operator T (d + j) c.1, indexed_component_mem_subalgebra m V c _⟩, indexed_operator_ideal_condition T _ _, ?_⟩
  have h_loc_21159 : T.ideal_tuple_condition (d + j + d₀) (D.1 * a₁.1) := by
    have := ideal_tuple_mul T hD h1
    rwa [show d + (d₀ + j) = d + j + d₀ by ring] at this
  have e : indexed_ring_operator T (d + j + d₀) (c * a₂ - D * a₁).1 = indexed_ring_operator T (d + j) c.1 * a₂.1 - D.1 * a₁.1 := by
    rw [show (c * a₂ - D * a₁).1 = a₂.1 * c.1 - D.1 * a₁.1 by push_cast; ring, indexed_operator_sub,
      indexed_operator_mul_homogeneous T d₀ a₂.1 h2 c.1, if_pos (by omega), Nat.add_sub_cancel,
      indexed_operator_homogeneous T _ _ h_loc_21159, if_pos rfl]
    ring
  have hr0 : r u = 0 := (hr.1 u).2 hu
  have hu' : u = ⟨indexed_ring_operator T (d + j) c.1, indexed_component_mem_subalgebra m V c _⟩ * a₂ - D * a₁ :=
    Subtype.ext (h_loc_5603.trans (e.trans rfl))
  rw [hu', map_sub, map_mul, map_mul, sub_eq_zero] at hr0
  have h3 : (r D * b) * r a₂ = r ⟨indexed_ring_operator T (d + j) c.1, indexed_component_mem_subalgebra m V c _⟩ * r a₂ := by
    rw [hr0, mul_assoc, hba]
  exact mul_right_cancel₀ h_loc_9568 h3

end tower_1

def intermediate_field_valuation_condition_56 : Prop := ∀ (T : CompatibleLevelOperators) (m : T.PadicComplexRealization) K π s, m.matrix_abs_value K → ∃ (d : ℕ) (D : T.R), T.ideal_tuple_condition d D ∧
  ∀ K' V p, K ≤ K' → m.matrix_abs_value K' → m.Num_100 V K' π s p → ∀ (κ : Type) [Field κ] (r : m.A V ⊤ →+* κ), ReductionCompatible r →
    ∃ D' : m.A V ⊤, D'.1 = D ∧ r D' ≠ 0 ∧ ∀ b, r.IsIntegralElem b → ∃ c : m.A V ⊤, r D' * b = r c

theorem integrality_of_integer_condition (h : intermediate_field_valuation_condition_56) : integral_valuation_descent_1 := by
  intro T m K π s hK
  obtain ⟨d, D, hD, H⟩ := h T m K π s hK
  refine ⟨d, D, hD, fun K' V p hKK' hK' hg κ _ r hr => ?_⟩
  obtain ⟨D', hD', eva_108, hc⟩ := H K' V p hKK' hK' hg κ r hr
  refine ⟨D', hD', eva_108, fun j b hb hint => ?_⟩
  obtain ⟨c, hc'⟩ := hc b hint
  exact exists_graded_quotient_lift m V r hr d D' (by rw [hD']; exact hD) j b hb c hc'

section euler
open Polynomial
open scoped Pointwise

theorem integral_lift_of_simple_root {R₀ κ : Type} [CommRing R₀] [IsDomain R₀] [IsIntegrallyClosed R₀] [Field κ]
    [Algebra R₀ κ] (hinj : Function.Injective (algebraMap R₀ κ)) (θ : κ) (G : R₀[X]) (hG : G.Monic)
    (h_loc_7428 : aeval θ G = 0) (hG' : aeval θ (derivative G) ≠ 0)
    (hgen : ∀ y : κ, ∃ u ∈ Algebra.adjoin R₀ {θ}, ∃ v ∈ Algebra.adjoin R₀ {θ}, v ≠ 0 ∧ y * v = u)
    (b : κ) (hb : IsIntegral R₀ b) : aeval θ (derivative G) * b ∈ Algebra.adjoin R₀ {θ} := by
  have : FaithfulSMul R₀ κ := (faithfulSMul_iff_algebraMap_injective R₀ κ).2 hinj
  letI : Algebra (FractionRing R₀) κ := FractionRing.liftAlgebra R₀ κ
  haveI : IsScalarTower R₀ (FractionRing R₀) κ := FractionRing.isScalarTower_liftAlgebra R₀ κ
  have hθ : IsIntegral R₀ θ := ⟨G, hG, h_loc_7428⟩
  obtain ⟨H, hH⟩ := minpoly.isIntegrallyClosed_dvd hθ h_loc_7428
  have first_period_eq : aeval θ (minpoly R₀ θ) = 0 := minpoly.aeval R₀ θ
  have has_deriv_at_radial_eval : aeval θ (derivative G) = aeval θ (derivative (minpoly R₀ θ)) * aeval θ H := by
    rw [hH, derivative_mul, map_add, map_mul, map_mul, first_period_eq, zero_mul, add_zero]
  have hM' : aeval θ (derivative (minpoly R₀ θ)) ≠ 0 := by
    intro h; apply hG'; rw [has_deriv_at_radial_eval, h, zero_mul]
  have leibniz_defect_le_1 : aeval θ (derivative (minpoly (FractionRing R₀) θ)) = aeval θ (derivative (minpoly R₀ θ)) := by
    rw [minpoly.isIntegrallyClosed_eq_field_fractions' (FractionRing R₀) hθ, derivative_map,
      aeval_map_algebraMap]
  have h_le_1331 : IsIntegral (FractionRing R₀) θ := hθ.tower_top
  have htop : Algebra.adjoin (FractionRing R₀) {θ} = ⊤ := by
    rw [← IntermediateField.adjoin_simple_toSubalgebra_of_isAlgebraic h_le_1331.isAlgebraic, eq_top_iff]
    intro y _
    obtain ⟨u, hu, v, wed_100, height_cons_one_le_sum, hyv⟩ := hgen y
    have hle : Algebra.adjoin R₀ {θ} ≤
        (IntermediateField.adjoin (FractionRing R₀) {θ}).toSubalgebra.restrictScalars R₀ := by
      rw [Algebra.adjoin_le_iff]
      intro z hz
      rw [Set.mem_singleton_iff.1 hz]
      exact IntermediateField.mem_adjoin_simple_self (FractionRing R₀) θ
    have hy : y = u * v⁻¹ := by rw [← hyv, mul_assoc, mul_inv_cancel₀ height_cons_one_le_sum, mul_one]
    rw [hy]
    exact (IntermediateField.adjoin (FractionRing R₀) {θ}).mul_mem (hle hu)
      ((IntermediateField.adjoin (FractionRing R₀) {θ}).inv_mem (hle wed_100))
  have h_loc_13009 : IntermediateField.adjoin (FractionRing R₀) {θ} = ⊤ := by
    rw [← IntermediateField.toSubalgebra_inj, IntermediateField.adjoin_simple_toSubalgebra_of_isAlgebraic h_le_1331.isAlgebraic,
      htop, IntermediateField.top_toSubalgebra]
  haveI : FiniteDimensional (FractionRing R₀) κ := by
    have h1 := IntermediateField.adjoin.finiteDimensional h_le_1331
    rw [h_loc_13009] at h1
    exact IntermediateField.topEquiv.toLinearEquiv.finiteDimensional
  have h_loc_3481 : IsSeparable (FractionRing R₀) θ := by
    apply (Polynomial.separable_iff_derivative_ne_zero (minpoly.irreducible h_le_1331)).2
    intro h0
    apply hM'
    rw [← leibniz_defect_le_1, h0, map_zero]
  haveI : Algebra.IsSeparable (FractionRing R₀) κ := by
    haveI h2 := (IntermediateField.isSeparable_adjoin_simple_iff_isSeparable (FractionRing R₀) κ).2 h_loc_3481
    refine ⟨fun y => ?_⟩
    have hy : y ∈ IntermediateField.adjoin (FractionRing R₀) {θ} := by rw [h_loc_13009]; trivial
    have h3 := Algebra.IsSeparable.isSeparable (FractionRing R₀) (⟨y, hy⟩ : IntermediateField.adjoin (FractionRing R₀) {θ})
    unfold IsSeparable at h3 ⊢
    rwa [IntermediateField.minpoly_eq] at h3
  have key := traceForm_dualSubmodule_adjoin R₀ (FractionRing R₀) htop hθ
  have h_exists_139 : b ∈ (Algebra.traceForm (FractionRing R₀) κ).dualSubmodule
      (Subalgebra.toSubmodule (Algebra.adjoin R₀ {θ})) := by
    rw [LinearMap.BilinForm.mem_dualSubmodule]
    intro a ha
    have hint : IsIntegral R₀ (b * a) := hb.mul (adjoin_le_integralClosure hθ ha)
    have trace_bound_of_entry_bounds := Algebra.isIntegral_trace (L := FractionRing R₀) hint
    obtain ⟨c, hc⟩ := IsIntegrallyClosed.isIntegral_iff.1 trace_bound_of_entry_bounds
    rw [Submodule.mem_one]
    exact ⟨c, by rw [hc, Algebra.traceForm_apply]⟩
  rw [key] at h_exists_139
  obtain ⟨a, ha, rfl⟩ := (Submodule.mem_smul_pointwise_iff_exists _ _ _).1 h_exists_139
  have e : aeval θ (derivative G) *
      ((aeval θ (derivative (minpoly (FractionRing R₀) θ)))⁻¹ • a) = aeval θ H * a := by
    rw [leibniz_defect_le_1, smul_eq_mul, has_deriv_at_radial_eval]
    field_simp
  rw [e]
  exact Subalgebra.mul_mem _ (Polynomial.aeval_mem_adjoin_singleton R₀ θ) ha

end euler

end finite_scale_index.IntegralValuations
