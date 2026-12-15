module
public import P.PadicComplexValuation_M36468

@[expose] public section

namespace Ari_102.PolynomialEliminationData
open Finset FiniteCombinatorics_1 Classical
open FiniteModularCombinatorics (modular_matrix_space)
open W (F)
open Comp (depends_on_one_coordinate integral_field_realization_norm_of_coords valuation_nat_cast_eq_one_of_ne_zero decode_encode_of_lt_two_pow binary_encoding_lt_two_pow binary_encoding_injective binary_encoding_eq_sum)
open Fintype (card)
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
noncomputable section

lemma tagged_sum_reindex {J N T V : Type} (nm : J → Option N) (affine_lie_morphism_of_torsion_fixed : J → Prop) (cd : N → T) (hcd : cd.Injective)
    {ac : J → Prop} {transformed_chart_value : J → F} {tg : J → T} {eigenvalue_valuation_eq_of_integral_left_mul : J → V} (val : N → V)
    (hac : ∀ i, ac i ↔ nm i ≠ none) (hro : ∀ i n, nm i = some n → transformed_chart_value i = algebraic_independent_of_adjoin_eq_top (affine_lie_morphism_of_torsion_fixed i))
    (polynomial_growth_of_matrix_bounds : ∀ i n, nm i = some n → tg i = cd n)
    (huniq : ∀ i k n, nm i = some n → nm k = some n → (affine_lie_morphism_of_torsion_fixed i ↔ affine_lie_morphism_of_torsion_fixed k) → i = k)
    (hex : ∀ i n, nm i = some n → ∃ k, nm k = some n ∧ (affine_lie_morphism_of_torsion_fixed k ↔ ¬ affine_lie_morphism_of_torsion_fixed i))
    (com_102 : ∀ i n, nm i = some n → ¬ affine_lie_morphism_of_torsion_fixed i → eigenvalue_valuation_eq_of_integral_left_mul i = val n) :
    tagged_family_compatible ac transformed_chart_value tg eigenvalue_valuation_eq_of_integral_left_mul ↔ ∀ i n, nm i = some n → affine_lie_morphism_of_torsion_fixed i → eigenvalue_valuation_eq_of_integral_left_mul i = val n := by
  have h_loc_23786 : ∀ i k n m, nm i = some n → nm k = some m → (tg i = tg k ↔ n = m) := fun i k n m hi hk => by
    rw [polynomial_growth_of_matrix_bounds i n hi, polynomial_growth_of_matrix_bounds k m hk, hcd.eq_iff]
  constructor
  · intro h i n hi hl
    obtain ⟨j, hj, ht, hr, wed_100, -⟩ := h i ((hac i).2 (by simp [hi]))
    obtain ⟨m, hm⟩ := Option.ne_none_iff_exists'.1 ((hac j).1 hj)
    obtain rfl := (h_loc_23786 i j n m hi hm).1 ht
    rw [wed_100, com_102 j n hm]
    intro hlj
    exact hr (by rw [hro i n hi, hro j n hm, indicator_eq_one_of_true hl, indicator_eq_one_of_true hlj])
  · intro h i hi
    obtain ⟨n, hn⟩ := Option.ne_none_iff_exists'.1 ((hac i).1 hi)
    have wed_100 : ∀ k, nm k = some n → eigenvalue_valuation_eq_of_integral_left_mul k = val n := fun k hk => by
      by_cases hl : affine_lie_morphism_of_torsion_fixed k
      · exact h k n hk hl
      · exact com_102 k n hk hl
    obtain ⟨j, hj, hlj⟩ := hex i n hn
    refine ⟨j, (hac j).2 (by simp [hj]), (h_loc_23786 i j n n hn hj).2 rfl, ?_, by rw [wed_100 i hn, wed_100 j hj], ?_⟩
    · rw [hro i n hn, hro j n hj]
      by_cases hl : affine_lie_morphism_of_torsion_fixed i
      · rw [indicator_eq_one_of_true hl, indicator_eq_zero_of_not (fun h' => hlj.1 h' hl)]; exact one_ne_zero
      · rw [indicator_eq_zero_of_not hl, indicator_eq_one_of_true (hlj.2 hl)]; exact zero_ne_one
    · intro k hk ht
      obtain ⟨m, hm⟩ := Option.ne_none_iff_exists'.1 ((hac k).1 hk)
      obtain rfl := (h_loc_23786 i k n m hn hm).1 ht
      by_cases e : affine_lie_morphism_of_torsion_fixed k ↔ affine_lie_morphism_of_torsion_fixed i
      · exact .inl (huniq k i n hm hn e)
      · exact .inr (huniq k j n hm hj (by tauto))

lemma transport_derivation_apply {J P : Type} [Fintype J] {ν : J → P} (hν : ν.Injective) (v : J → F) (j : J) :
    exists_full_root_presentation (fun _ => 1) ν v (ν j) = v j := by
  simp [exists_full_root_presentation, hν.eq_iff, sum_indicator_eq_mul]

lemma FiniteAdditiveEncoding.projection_code_injective (𝓛 : FiniteAdditiveEncoding) : 𝓛.exists_bounded_projection_code.Injective := by
  intro n m h
  have h1 : n.1 = m.1 := funext fun t => congrFun h (.inl t)
  have h2 : 𝓛.cn n.2 = 𝓛.cn m.2 := funext fun t => congrFun h (.inr t)
  exact Prod.ext h1 (𝓛.cn.injective h2)

namespace SplitIndexSystem
variable {𝓛 : FiniteAdditiveEncoding} {p : SplitIndexSystem 𝓛}

lemma selected_weight_index_eq_some_iff (hp : p.AffineRelationSystem) {n : 𝓛.NormalizedWeightCoordinates} {c : Fin (𝓛.H + 1)} :
    p.selected_weight_index n = some c ↔ ∃ g k s, p.src (g, c, k) s = some n := by
  unfold selected_weight_index
  constructor
  · split_ifs with h
    · intro e
      obtain rfl := Option.some_inj.1 e
      exact ⟨_, _, _, h.choose_spec⟩
    · simp
  · rintro ⟨g, k, s, hs⟩
    have h : ∃ s : 𝓛.fin_200 × 𝓛.EvenHeightInequalities, p.src s.1 s.2 = some n := ⟨((g, c, k), s), hs⟩
    simp only [h, ↓reduceDIte, (hp.1 n _ _ _ _ h.choose_spec hs).1]

lemma derivative_weight_eq_iff (hp : p.AffineRelationSystem) (hb : 𝓛.H + 1 ≤ 2 ^ 𝓛.b) (o : modular_matrix_space 𝓛.T × 𝓛.integer_index) (c : Fin (𝓛.H + 1)) :
    integral_field_realization_norm_of_coords (p.addition_formula_derivatives o) = c ↔ p.selected_weight_index (o.1, .inl o.2) = some c := by
  obtain ⟨d, hd⟩ := Option.ne_none_iff_exists'.1 (hp.2.1 o.1 o.2)
  simp only [addition_formula_derivatives, hd, Option.elim]
  rw [decode_encode_of_lt_two_pow (lt_of_lt_of_le d.2 hb), Fin.val_inj, Option.some_inj]

structure IsCompatibleSplitIndex (p : SplitIndexSystem 𝓛) : Prop where
  inj : (𝓛.ψ p.addition_formula_derivatives).Injective
  cell : ∀ o g q, 𝓛.ψ p.addition_formula_derivatives o = (g, .inl q) → p.selected_weight_index (o.1, .inl o.2) = some q.1

lemma finite_relation_data_of_height_bound (hp : p.AffineRelationSystem) (hψ : 𝓛.LaurentSeriesSpecialization) (hb : 𝓛.H + 1 ≤ 2 ^ 𝓛.b) : p.IsCompatibleSplitIndex := by
  have h := hψ p.addition_formula_derivatives (fun γ => by
      convert hp.2.2.2.2 γ using 2
      ext o
      simp [derivative_weight_eq_iff hp hb])
    fun o => by
      obtain ⟨d, hd⟩ := Option.ne_none_iff_exists'.1 (hp.2.1 o.1 o.2)
      rw [(derivative_weight_eq_iff hp hb o d).2 hd]
      exact d.2
  exact ⟨h.1, fun o g q hq => (derivative_weight_eq_iff hp hb o q.1).1 (h.2 o g q hq)⟩

variable {c : Fin (𝓛.H + 1)} {g : modular_matrix_space 𝓛.T} {n : 𝓛.NormalizedWeightCoordinates}

lemma eval_tagged_role_inl {s : 𝓛.complex_parameter_condition_1 × 𝓛.EvenHeightInequalities} : p.eval_tagged_role c g (.inl s) = p.src (g, c, s.1) s.2 := rfl

lemma selected_left_eq_some_iff (hψ : p.IsCompatibleSplitIndex) {q : Fin 𝓛.π} : p.eval_tagged_role c g (.inr (.inl q)) = some n ↔
    ∃ o, 𝓛.ψ p.addition_formula_derivatives o = (g, .inl (c, q)) ∧ (o.1, .inl o.2) = n := by
  simp only [eval_tagged_role, Sum.elim_inr, Sum.elim_inl]
  split_ifs with h
  · rw [Option.some_inj]
    constructor
    · rintro rfl
      exact ⟨_, h.choose_spec, rfl⟩
    · rintro ⟨o, ho, rfl⟩
      rw [hψ.inj (h.choose_spec.trans ho.symm)]
  · simp only [false_iff]
    rintro ⟨o, ho, -⟩
    exact h ⟨o, ho⟩

lemma selected_right_eq_some_iff (hψ : p.IsCompatibleSplitIndex) {r : Fin 𝓛.ThetaAdditionLaw} : p.eval_tagged_role c g (.inr (.inr (.inl r))) = some n ↔
    ∃ o, 𝓛.ψ p.addition_formula_derivatives o = (g, .inr r) ∧ p.selected_weight_index (o.1, .inl o.2) = some c ∧ (o.1, .inl o.2) = n := by
  simp only [eval_tagged_role, Sum.elim_inr, Sum.elim_inl]
  split_ifs with h
  · rw [Option.some_inj]
    constructor
    · rintro rfl
      exact ⟨_, h.choose_spec.1, h.choose_spec.2, rfl⟩
    · rintro ⟨o, ho, -, rfl⟩
      rw [hψ.inj (h.choose_spec.1.trans ho.symm)]
  · simp only [false_iff]
    rintro ⟨o, ho, hc, -⟩
    exact h ⟨o, ho, hc⟩

lemma selected_auxiliary_eq_some_iff {u : Fin 𝓛.ArithmeticProjectorData × Bool ⊕ Fin 𝓛.skew_adjoint_of_hermitian_contraction} : p.eval_tagged_role c g (.inr (.inr (.inr u))) = some n ↔
    p.selected_weight_index (g, .inr u) = some c ∧ (g, .inr u) = n := by
  simp only [eval_tagged_role, Sum.elim_inr]
  split_ifs with h <;> simp [h]

def split_weight_coordinates (p : SplitIndexSystem 𝓛) (n : 𝓛.NormalizedWeightCoordinates) : modular_matrix_space 𝓛.T × 𝓛.complex_scalar_tuple_condition :=
  n.2.elim (fun q => ((𝓛.ψ p.addition_formula_derivatives (n.1, q)).1, .inr ((𝓛.ψ p.addition_formula_derivatives (n.1, q)).2.map Prod.snd .inl)))
    fun u => (n.1, .inr (.inr (.inr u)))

lemma split_weight_snd_not_left : ¬ (p.split_weight_coordinates n).2.isLeft := by
  obtain ⟨g, q | u⟩ := n <;> simp [split_weight_coordinates]

lemma selected_role_eq_some_iff (hψ : p.IsCompatibleSplitIndex) {i : modular_matrix_space 𝓛.T × 𝓛.complex_scalar_tuple_condition} (hi : ¬ i.2.isLeft) :
    p.eval_tagged_role c i.1 i.2 = some n ↔ i = p.split_weight_coordinates n ∧ p.selected_weight_index n = some c := by
  constructor
  · obtain ⟨g, _ | q | r | u⟩ := i
    · simp at hi
    · rw [selected_left_eq_some_iff hψ]
      rintro ⟨o, ho, rfl⟩
      exact ⟨by simp [split_weight_coordinates, ho], hψ.cell o g (c, q) ho⟩
    · rw [selected_right_eq_some_iff hψ]
      rintro ⟨o, ho, hc, rfl⟩
      exact ⟨by simp [split_weight_coordinates, ho], hc⟩
    · rw [selected_auxiliary_eq_some_iff]
      rintro ⟨hc, rfl⟩
      exact ⟨rfl, hc⟩
  · rintro ⟨rfl, hc⟩
    obtain ⟨g, w | u⟩ := n
    · rcases hk : 𝓛.ψ p.addition_formula_derivatives (g, w) with ⟨g', ⟨d, q⟩ | r⟩
      · obtain rfl : d = c := Option.some_inj.1 ((hψ.cell _ _ _ hk).symm.trans hc)
        simp only [split_weight_coordinates, Sum.elim_inl, hk, Sum.map_inl]
        exact (selected_left_eq_some_iff hψ).2 ⟨(g, w), hk, rfl⟩
      · simp only [split_weight_coordinates, Sum.elim_inl, hk, Sum.map_inr]
        exact (selected_right_eq_some_iff hψ).2 ⟨(g, w), hk, hc, rfl⟩
    · exact selected_auxiliary_eq_some_iff.2 ⟨hc, rfl⟩

lemma tagged_role_unique_same_side (hp : p.AffineRelationSystem) (hψ : p.IsCompatibleSplitIndex) (i k : modular_matrix_space 𝓛.T × 𝓛.complex_scalar_tuple_condition) (hi : p.eval_tagged_role c i.1 i.2 = some n)
    (hk : p.eval_tagged_role c k.1 k.2 = some n) (e : i.2.isLeft ↔ k.2.isLeft) : i = k := by
  by_cases h : i.2.isLeft
  · obtain ⟨g, s | _⟩ := i
    · obtain ⟨g', s' | _⟩ := k
      · obtain ⟨h1, h2⟩ := hp.1 n _ _ _ _ hi hk
        have hg : g = g' := congrArg Prod.fst h1
        have hs : s = s' := Prod.ext (congrArg (fun x => x.2.2) h1) h2
        subst hg hs
        rfl
      · simp at e
    · simp at h
  · rw [((selected_role_eq_some_iff hψ h).1 hi).1, ((selected_role_eq_some_iff hψ ((not_congr e).1 h)).1 hk).1]

lemma exists_opposite_tagged_role (hp : p.AffineRelationSystem) (hψ : p.IsCompatibleSplitIndex) (i : modular_matrix_space 𝓛.T × 𝓛.complex_scalar_tuple_condition) (hi : p.eval_tagged_role c i.1 i.2 = some n) :
    ∃ k : modular_matrix_space 𝓛.T × 𝓛.complex_scalar_tuple_condition, p.eval_tagged_role c k.1 k.2 = some n ∧ (k.2.isLeft ↔ ¬ i.2.isLeft) := by
  by_cases h : i.2.isLeft
  · obtain ⟨g, s | _⟩ := i
    · have hc := (selected_weight_index_eq_some_iff hp).2 ⟨g, s.1, s.2, hi⟩
      exact ⟨p.split_weight_coordinates n, (selected_role_eq_some_iff hψ split_weight_snd_not_left).2 ⟨rfl, hc⟩, by simp [split_weight_snd_not_left]⟩
    · simp at h
  · obtain ⟨g, k, s, hs⟩ := (selected_weight_index_eq_some_iff hp).1 ((selected_role_eq_some_iff hψ h).1 hi).2
    exact ⟨(g, .inl (k, s)), hs, by simp [h]⟩
end SplitIndexSystem

end
end Ari_102.PolynomialEliminationData
