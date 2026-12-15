module

public import P.BranchedFiberData_M14232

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

namespace indexed_series_transform

lemma box_mono_of_eq (i : ℕ) (σ : SignType) (h : ℤ) : mono i (σ, h) = (σ : DifferentialHeightData) * mono i (1, h) := by
  rcases σ with _ | _ | _ <;> simp [mono]
lemma monomial_zero_exponent (i : ℕ) (σ : SignType) : mono i (σ, 0) = (σ : DifferentialHeightData) := by
  rw [box_mono_of_eq, mono, Finsupp.single_zero]; exact mul_one _
lemma mono_zero_left (i : ℕ) (h : ℤ) : mono i (0, h) = 0 := by simp [mono]
lemma mono_ite_zero (i : ℕ) (p : Prop) {_ : Decidable p} (a : SignType × ℤ) :
    mono i (if p then a else (0, 0)) = algebraic_independent_of_adjoin_eq_top p * mono i a := by
  by_cases h : p <;> simp [h, mono_zero_left]

def SignedNeighborSystem (V : Val) (i : ℕ) {κ : Type} (ψ : (κ → F) → SignType × ℤ) : Prop :=
  ∀ (ι : Type) [Nonempty ι] (g : (ι → F) → κ → F), (∀ k, depends_on_one_coordinate (g · k)) → joint_weight_filtration 1 fun x => mono i (ψ (g x))

structure SignOrderData where
  κ : Type
  [fin : Fintype κ]
  ψ : (κ → F) → SignType × ℤ
attribute [instance] SignOrderData.fin

lemma exists_bounded_sign_labeling {M : Type} [Fintype M] [Nonempty M] (hM : card M ≤ 256) (T : M → SignOrderData) {a R : ℕ}
    (ha : ∀ m, card (T m).κ ≤ a) (hR : ∀ m y, |((T m).ψ y).2| ≤ R) :
    ∃ φ : (Fin (a + 8) → F) → SignType × ℤ, (∀ y, |(φ y).2| ≤ R) ∧
      ∀ (V : Val) (i : ℕ), V.BaseChangeCompatibility i φ → ∀ m, SignedNeighborSystem V i (T m).ψ := by
  obtain ⟨complexity_select_option⟩ : Nonempty (M ↪ (Fin 8 → F)) := Function.Embedding.nonempty_of_card_le (by simpa using hM)
  have e : ∀ m, (T m).κ ↪ Fin a := fun m =>
    (Function.Embedding.nonempty_of_card_le (by simpa using ha m)).some
  obtain ⟨dec, hd⟩ : ∃ dec : (Fin 8 → F) → M, ∀ m, dec (complexity_select_option m) = m := ⟨_, Function.leftInverse_invFun complexity_select_option.injective⟩
  refine ⟨fun y => (T (dec fun k => y (Fin.natAdd a k))).ψ fun k => y (Fin.castAdd 8 (e _ k)), fun y => hR _ _,
    fun V i hV m ι _ g hg => ?_⟩
  refine joint_weight_filtration_congr (joint_weight_filtration.exists_integral_matrix_of_real_roots hV (g := fun x => Fin.append (Function.extend (e m) (g x) 0) (complexity_select_option m)) fun k => ?_)
    fun x => ?_
  · induction k using Fin.addCases <;> simp only [Fin.append_left, Fin.append_right]
    · simp only [Function.extend_def]
      exact depends_on_one_coordinate.depends_on_one_coordinate_dite (fun _ => hg _) fun _ => depends_on_one_coordinate.const _
    · exact depends_on_one_coordinate.const _
  · have key : ∀ m', m' = m → (T m).ψ (g x) = (T m').ψ fun k =>
        Fin.append (Function.extend (e m) (g x) 0) (complexity_select_option m) (Fin.castAdd 8 (e m' k)) := by
      rintro _ rfl
      simp only [Fin.append_left, (e _).injective.extend_apply]
    exact congrArg _ (key _ (by simp only [Fin.append_right, hd]))

def lattice_product_comparison {ConvexCoordinateChart E : Type} (f : (ConvexCoordinateChart → F) → E → F) (y : ConvexCoordinateChart ⊕ E → F) : SignType × ℤ :=
  if (fun k => y (.inr k)) = f fun k => y (.inl k) then (1, 0) else (0, 0)
lemma lattice_comparison_snd_eq_zero {ConvexCoordinateChart E : Type} (f : (ConvexCoordinateChart → F) → E → F) (y : ConvexCoordinateChart ⊕ E → F) : (lattice_product_comparison f y).2 = 0 := by
  unfold lattice_product_comparison; split_ifs <;> rfl
lemma graph_comparison_eq_evaluation_condition {ConvexCoordinateChart E : Type} (i : ℕ) (f : (ConvexCoordinateChart → F) → E → F) (c : ConvexCoordinateChart → F) (a : E → F) :
    mono i (lattice_product_comparison f (Sum.elim c a)) = algebraic_independent_of_adjoin_eq_top (a = f c) :=
  (mono_ite_zero ..).trans (by rw [monomial_zero_exponent]; exact mul_one _)

variable [V : Val] {ι ConvexCoordinateChart E polar_bilinear_form J : Type} {s i : ℕ}

lemma coordinate_functional_bound [Nonempty ι] [Fintype polar_bilinear_form] [Fintype E] {f : (ConvexCoordinateChart → F) → E → F} (hf : SignedNeighborSystem V i (lattice_product_comparison f))
    {cd : (ι → F) → polar_bilinear_form → ConvexCoordinateChart → F} (hc : ∀ b k, depends_on_one_coordinate (cd · b k)) {Φ : (ι ⊕ polar_bilinear_form × E → F) → DifferentialHeightData} (h : joint_weight_filtration s Φ) :
    joint_weight_filtration (card (polar_bilinear_form × E) + (card polar_bilinear_form + s)) fun x => Φ (Sum.elim x fun p => f (cd x p.1) p.2) := by
  have h1 := joint_weight_filtration_prod fun b : polar_bilinear_form => hf (ι ⊕ polar_bilinear_form × E)
    (fun x => Sum.elim (cd (fun j => x (.inl j)) b) fun k => x (.inr (b, k)))
    (by rintro (k | k); exacts [(hc b k).exists_polynomial_lift_with_support Sum.inl, depends_on_one_coordinate.exists_complex_lattice_realization _])
  refine joint_weight_filtration_congr (growth_le_of_power_bound (joint_weight_sum (h1.mul h)) (by simp)) fun x => ?_
  simp only [graph_comparison_eq_evaluation_condition, Sum.elim_inl, Sum.elim_inr, prod_indicator_eq_indicator_forall]
  rw [← sum_indicator_eq_mul (fun p : polar_bilinear_form × E => f (cd x p.1) p.2) fun a => Φ (Sum.elim x a)]
  refine sum_congr rfl fun a _ => ?_
  simp only [funext_iff, Prod.forall]

lemma residual_weight_bound [Nonempty ι] [Fintype J] {a : (ι → F) → J → F} (ha : ∀ j, depends_on_one_coordinate (a · j)) (Q : ℕ → Prop) :
    joint_weight_filtration (4000 * (card J + 1)) fun x => algebraic_independent_of_adjoin_eq_top (Q (wt (a x))) := by
  have h1 : card J < 2 ^ (Nat.log 2 (card J) + 1) := Nat.lt_pow_succ_log_self one_lt_two _
  have h2 : 2 ^ (Nat.log 2 (card J) + 1) ≤ 2 * card J + 2 := by
    rcases (card J).eq_zero_or_pos with h | h
    · simp [h]
    · have := Nat.pow_log_le_self 2 h.ne'
      rw [pow_succ]; omega
  have h3 : Nat.log 2 (card J) ≤ card J := Nat.log_le_self _ _
  generalize Nat.log 2 (card J) = l at h1 h2 h3
  refine growth_le_of_power_bound (joint_weight_of_graph (joint_weight_filtration_and (joint_weight_filtration_of_coordinate_dependence (w := l + 1) (fun j => (ha j).exists_polynomial_lift_with_support Sum.inl) fun k => depends_on_one_coordinate.exists_complex_lattice_realization (.inr k))
    (coordinate_dependence_scalar_condition (fun k => depends_on_one_coordinate.exists_complex_lattice_realization (.inr k)) fun o => algebraic_independent_of_adjoin_eq_top (Q (integral_field_realization_norm_of_coords o)))) (fun x => valuation_nat_cast_eq_one_of_ne_zero (l + 1) (wt (a x))) fun x o => ?_)
    (by simp only [Fintype.card_fin]; omega)
  simp only [Sum.elim_inl, Sum.elim_inr]
  refine ⟨fun h => ⟨tuple_eq_of_code h.1, h.1 ▸ h.2⟩, ?_⟩
  rintro ⟨rfl, h⟩
  have : integral_field_realization_norm_of_coords (valuation_nat_cast_eq_one_of_ne_zero (l + 1) (wt (a x))) = wt (a x) := decode_encode_of_lt_two_pow ((card_le_univ _).trans_lt h1)
  exact ⟨this, this.symm ▸ h⟩

lemma coordinatewise_output_bound [Fintype J] {O : Type} {N σ : ℕ} (ε : O ≃ Fin N) {act val : (ι → F) → J → F}
    {out : (ι → F) → O → F} (h : card J + N ≤ 2 ^ σ) (ha : ∀ j, depends_on_one_coordinate (act · j)) (wed_100 : ∀ j, depends_on_one_coordinate (val · j))
    (ho : ∀ j, depends_on_one_coordinate (out · j)) : joint_weight_filtration (10 ^ 5 * (card J + N) * (σ + 2) ^ 3) fun x =>
      algebraic_independent_of_adjoin_eq_top (∀ o, out x o = lie_word_functional_of_card_bound (act x · = 1) (val x) (ε o)) := by
  refine joint_weight_filtration_congr (growth_le_of_power_bound (equivariant_level_comparison_1 ι J Unit σ N act (fun x j _ => val x j) (fun x k _ => out x (ε.symm k)) h ha
    (fun j _ => wed_100 j) fun j _ => ho _) ?_) fun x => indicator_congr ?_
  · rw [pow_succ' (σ + 2) 2]
    rw [mul_assoc (10 ^ 5 * (card J + N)), Fintype.card_unit]
    exact Nat.mul_le_mul_left _ (Nat.mul_le_mul (by omega) (Nat.pow_le_pow_left (by omega) 2))
  · simp only [funext_iff, lie_functional_apply_coordinate, ε.surjective.forall, Equiv.symm_apply_apply, forall_const]

omit V in
lemma lie_word_functional_vanishes_of_small_weight [Fintype J] {a : J → F} {n : ℕ} (h : wt a ≤ n) (v : J → F) : lie_word_functional_of_card_bound (a · = 1) v n = 0 :=
  @lie_functional_eq_zero_of_card_le Val.aeval_zero_of_universal_vanishing _ _ _ _ _ _ _ (by unfold wt at h; convert h)

omit V in
lemma functional_eq_iff_coordinates_eq [Fintype J] {O : Type} {N : ℕ} (ε : O ≃ Fin N) {a : J → F} (hS : wt a ≤ N) (v v' : J → F) :
    (∀ o, lie_word_functional_of_card_bound (a · = 1) v (ε o) = lie_word_functional_of_card_bound (a · = 1) v' (ε o)) ↔ ∀ j, a j = 1 → v j = v' j := by
  refine ⟨fun h j hj => ?_, fun h o => by rw [@functional_congr_restrict Val.aeval_zero_of_universal_vanishing _ _ (a · = 1) _ _ h]⟩
  have := h (ε.symm ⟨exi_111 (a · = 1) j, (@submodule_indices_lt Val.aeval_zero_of_universal_vanishing _ _ (a · = 1) _ hj).trans_le (by unfold wt at hS; convert hS)⟩)
  simpa only [Equiv.apply_symm_apply, @functional_apply_of_mem Val.aeval_zero_of_universal_vanishing _ _ _ _ (a · = 1) _ _ hj] using this

end indexed_series_transform
end
end Ari_102.PolynomialEliminationData
