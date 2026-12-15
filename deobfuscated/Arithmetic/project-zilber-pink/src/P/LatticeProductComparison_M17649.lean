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
  cases σ <;> simp [mono, AddMonoidAlgebra.single_mul_single, AddMonoidAlgebra.one_def]
lemma monomial_zero_exponent (i : ℕ) (σ : SignType) : mono i (σ, 0) = (σ : DifferentialHeightData) := by
  cases σ <;> simp [mono, AddMonoidAlgebra.one_def]
lemma mono_zero_left (i : ℕ) (h : ℤ) : mono i (0, h) = 0 := by
  simp [mono]
lemma mono_ite_zero (i : ℕ) (p : Prop) {_ : Decidable p} (a : SignType × ℤ) :
    mono i (if p then a else (0, 0)) = algebraic_independent_of_adjoin_eq_top p * mono i a := by
  by_cases hp : p <;> simp [hp, indicator_eq_one_of_true, indicator_eq_zero_of_not, mono_zero_left]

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
  obtain ⟨complexity_select_option⟩ : Nonempty (M ↪ (Fin 8 → F)) :=
    Function.Embedding.nonempty_of_card_le (by simpa [Fintype.card_fun, ZMod.card] using hM)
  have e : ∀ m, (T m).κ ↪ Fin a := fun m => (Function.Embedding.nonempty_of_card_le (by simpa using ha m)).some
  refine ⟨fun y => (T (Function.invFun complexity_select_option fun j => y (Fin.natAdd a j))).ψ fun k =>
    y (Fin.castAdd 8 (e (Function.invFun complexity_select_option fun j => y (Fin.natAdd a j)) k)), fun y => hR _ _, ?_⟩
  intro V i hV m ι _ g hg
  refine joint_weight_filtration_congr (joint_weight_filtration.exists_integral_matrix_of_real_roots (V₀ := V) hV (g := fun x => Fin.append (Function.extend (e m) (g x) 0) (complexity_select_option m)) ?_)
    fun x => ?_
  · intro k
    induction k using Fin.addCases with
    | left j =>
      simp only [Fin.append_left]
      by_cases hj : ∃ k', e m k' = j
      · obtain ⟨k', rfl⟩ := hj
        simpa [(e m).injective.extend_apply] using hg k'
      · have : (fun x => Function.extend (e m) (g x) 0 j) = fun _ => 0 :=
          funext fun x => by rw [Function.extend_apply' _ _ _ hj]; rfl
        rw [this]; exact depends_on_one_coordinate.const 0
    | right j => simpa [Fin.append_right] using depends_on_one_coordinate.const (ι := ι) (complexity_select_option m j)
  · have hd : (Function.invFun complexity_select_option fun j => Fin.append (Function.extend (e m) (g x) 0) (complexity_select_option m) (Fin.natAdd a j)) = m := by
      simp only [Fin.append_right]; exact Function.leftInverse_invFun complexity_select_option.injective m
    have key : ∀ m', m' = m → (T m').ψ (fun k => Fin.append (Function.extend (e m) (g x) 0) (complexity_select_option m)
        (Fin.castAdd 8 (e m' k))) = (T m).ψ (g x) := by
      rintro _ rfl; congr 1; funext k; rw [Fin.append_left]; exact (e _).injective.extend_apply _ _ _
    exact (congrArg (mono i) (key _ hd)).symm

def lattice_product_comparison {ConvexCoordinateChart E : Type} (f : (ConvexCoordinateChart → F) → E → F) (y : ConvexCoordinateChart ⊕ E → F) : SignType × ℤ :=
  if (fun k => y (.inr k)) = f fun k => y (.inl k) then (1, 0) else (0, 0)
lemma lattice_comparison_snd_eq_zero {ConvexCoordinateChart E : Type} (f : (ConvexCoordinateChart → F) → E → F) (y : ConvexCoordinateChart ⊕ E → F) : (lattice_product_comparison f y).2 = 0 := by
  unfold lattice_product_comparison; split_ifs <;> rfl
lemma graph_comparison_eq_evaluation_condition {ConvexCoordinateChart E : Type} (i : ℕ) (f : (ConvexCoordinateChart → F) → E → F) (c : ConvexCoordinateChart → F) (a : E → F) :
    mono i (lattice_product_comparison f (Sum.elim c a)) = algebraic_independent_of_adjoin_eq_top (a = f c) := by
  by_cases h : a = f c <;> simp [lattice_product_comparison, h, indicator_eq_one_of_true, indicator_eq_zero_of_not, monomial_zero_exponent]

variable [V : Val] {ι ConvexCoordinateChart E polar_bilinear_form J : Type} {s i : ℕ}

lemma coordinate_functional_bound [Nonempty ι] [Fintype polar_bilinear_form] [Fintype E] {f : (ConvexCoordinateChart → F) → E → F} (hf : SignedNeighborSystem V i (lattice_product_comparison f))
    {cd : (ι → F) → polar_bilinear_form → ConvexCoordinateChart → F} (hc : ∀ b k, depends_on_one_coordinate (cd · b k)) {Φ : (ι ⊕ polar_bilinear_form × E → F) → DifferentialHeightData} (h : joint_weight_filtration s Φ) :
    joint_weight_filtration (card (polar_bilinear_form × E) + (card polar_bilinear_form + s)) fun x => Φ (Sum.elim x fun p => f (cd x p.1) p.2) := by
  have hb : ∀ b : polar_bilinear_form, joint_weight_filtration 1 fun y : ι ⊕ polar_bilinear_form × E → F =>
      mono i (lattice_product_comparison f (Sum.elim (cd (fun j => y (.inl j)) b) fun e => y (.inr (b, e)))) := fun b =>
    hf _ _ (by
      rintro (k | e)
      · simpa using (hc b k).exists_polynomial_lift_with_support Sum.inl
      · simpa using depends_on_one_coordinate.exists_complex_lattice_realization (Sum.inr (b, e) : ι ⊕ polar_bilinear_form × E))
  refine joint_weight_filtration.mono (joint_weight_sum ((joint_weight_filtration_prod hb).mul h)) (by simp) fun x => ?_
  refine (Fintype.sum_congr _ (fun u => algebraic_independent_of_adjoin_eq_top (u = fun p : polar_bilinear_form × E => f (cd x p.1) p.2) * Φ (Sum.elim x u))
    fun u => ?_).trans (sum_indicator_eq_mul (fun p : polar_bilinear_form × E => f (cd x p.1) p.2) fun u => Φ (Sum.elim x u))
  simp only [Sum.elim_inl, Sum.elim_inr, graph_comparison_eq_evaluation_condition, prod_indicator_eq_indicator_forall]
  congr 1
  exact indicator_congr ⟨fun H => funext fun p => congrFun (H p.1) p.2, fun H b => funext fun e => congrFun H (b, e)⟩

lemma residual_weight_bound [Nonempty ι] [Fintype J] {a : (ι → F) → J → F} (ha : ∀ j, depends_on_one_coordinate (a · j)) (Q : ℕ → Prop) :
    joint_weight_filtration (4000 * (card J + 1)) fun x => algebraic_independent_of_adjoin_eq_top (Q (wt (a x))) := by
  obtain ⟨l, h1, h2⟩ : ∃ l, card J < 2 ^ (l + 1) ∧ 2 ^ (l + 1) ≤ 2 * card J + 2 := by
    refine ⟨Nat.log 2 (card J), Nat.lt_pow_succ_log_self (by norm_num) _, ?_⟩
    rcases Nat.eq_zero_or_pos (card J) with h0 | h0
    · simp [h0]
    · have := Nat.pow_log_le_self 2 h0.ne'; rw [pow_succ]; omega
  have h3 : l + 1 < 2 ^ (l + 1) := Nat.lt_two_pow_self
  have hA : ∀ j, depends_on_one_coordinate fun y : ι ⊕ Fin (l + 1) → F => a (fun i => y (.inl i)) j := fun j => (ha j).exists_polynomial_lift_with_support Sum.inl
  have hO : ∀ k : Fin (l + 1), depends_on_one_coordinate fun y : ι ⊕ Fin (l + 1) → F => y (.inr k) := fun k => depends_on_one_coordinate.exists_complex_lattice_realization _
  refine growth_le_of_power_bound (joint_weight_of_graph (joint_weight_filtration_and (joint_weight_filtration_of_coordinate_dependence hA hO) (coordinate_dependence_scalar_condition hO fun z => algebraic_independent_of_adjoin_eq_top (Q (integral_field_realization_norm_of_coords z))))
    (fun x => valuation_nat_cast_eq_one_of_ne_zero (l + 1) (wt (a x))) (q := fun x => Q (wt (a x))) fun x b => ?_) ?_
  · simp only [Sum.elim_inl, Sum.elim_inr]
    have hw : wt (a x) < 2 ^ (l + 1) :=
      lt_of_le_of_lt ((Finset.card_filter_le _ _).trans Finset.card_univ.le) h1
    constructor
    · rintro ⟨e1, e2⟩; exact ⟨tuple_eq_of_code e1, e1 ▸ e2⟩
    · rintro ⟨rfl, hq⟩; rw [decode_encode_of_lt_two_pow hw]; exact ⟨rfl, hq⟩
  · simp only [Fintype.card_fin]
    generalize 2 ^ (l + 1) = P at *
    omega

lemma coordinatewise_output_bound [Fintype J] {O : Type} {N σ : ℕ} (ε : O ≃ Fin N) {act val : (ι → F) → J → F}
    {out : (ι → F) → O → F} (h : card J + N ≤ 2 ^ σ) (ha : ∀ j, depends_on_one_coordinate (act · j)) (wed_100 : ∀ j, depends_on_one_coordinate (val · j))
    (ho : ∀ j, depends_on_one_coordinate (out · j)) : joint_weight_filtration (10 ^ 5 * (card J + N) * (σ + 2) ^ 3) fun x =>
      algebraic_independent_of_adjoin_eq_top (∀ o, out x o = lie_word_functional_of_card_bound (act x · = 1) (val x) (ε o)) := by
  refine joint_weight_filtration.mono (equivariant_level_comparison_1 ι J Unit σ N act (fun x j _ => val x j) (fun x i _ => out x (ε.symm i)) h ha
    (fun j _ => wed_100 j) (fun i _ => ho _)) ?_ fun x => indicator_congr ?_
  · have : (1 + σ + 1) * (σ + 1) ^ 2 ≤ (σ + 2) ^ 3 := by
      rw [show (σ + 2) ^ 3 = (σ + 2) * (σ + 2) ^ 2 by ring]
      exact Nat.mul_le_mul (by omega) (Nat.pow_le_pow_left (by omega) 2)
    simp only [Fintype.card_unit]
    calc _ = 10 ^ 5 * (card J + N) * ((1 + σ + 1) * (σ + 1) ^ 2) := by ring
      _ ≤ _ := Nat.mul_le_mul_left _ this
  · constructor
    · intro H o; simpa [lie_functional_apply_coordinate] using congrFun (H (ε o)) ()
    · intro H i; funext u; simpa [lie_functional_apply_coordinate] using H (ε.symm i)

omit V in
lemma lie_word_functional_vanishes_of_small_weight [Fintype J] {a : J → F} {n : ℕ} (h : wt a ≤ n) (v : J → F) : lie_word_functional_of_card_bound (a · = 1) v n = 0 := by
  exact lie_functional_eq_zero_of_card_le (V₀ := Val.aeval_zero_of_universal_vanishing) (by unfold wt at h; convert h)

omit V in
lemma functional_eq_iff_coordinates_eq [Fintype J] {O : Type} {N : ℕ} (ε : O ≃ Fin N) {a : J → F} (hS : wt a ≤ N) (v v' : J → F) :
    (∀ o, lie_word_functional_of_card_bound (a · = 1) v (ε o) = lie_word_functional_of_card_bound (a · = 1) v' (ε o)) ↔ ∀ j, a j = 1 → v j = v' j := by
  refine ⟨fun H j hj => ?_, fun H o => by rw [@functional_congr_restrict Val.aeval_zero_of_universal_vanishing _ _ _ _ _ H]⟩
  have hr : exi_111 (a · = 1) j < N :=
    lt_of_lt_of_le (submodule_indices_lt (V₀ := Val.aeval_zero_of_universal_vanishing) (S := (a · = 1)) hj) (by unfold wt at hS; convert hS)
  simpa [functional_apply_of_mem (V₀ := Val.aeval_zero_of_universal_vanishing) (S := (a · = 1)) hj] using H (ε.symm ⟨_, hr⟩)

end indexed_series_transform
end
end Ari_102.PolynomialEliminationData
