module

public import P.ExistsIntegralRegularRepresentation_M71847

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
variable [Val]

lemma joint_weight_coordinate_test (n : ℕ) : ∀ {ι : Type} {a b c : (ι → F) → Fin n → F} {ci : (ι → F) → F},
    (∀ i, depends_on_one_coordinate (a · i)) → (∀ i, depends_on_one_coordinate (b · i)) → (∀ i, depends_on_one_coordinate (c · i)) → depends_on_one_coordinate ci →
    joint_weight_filtration (6 * n + 1) fun x => algebraic_independent_of_adjoin_eq_top (integral_field_realization_norm_of_coords (c x) = integral_field_realization_norm_of_coords (a x) + integral_field_realization_norm_of_coords (b x) + (ci x).val) := by
  induction n with
  | zero =>
    exact fun _ _ _ hi => (joint_weight_filtration_ternary hi hi hi fun i _ _ => 0 = i.val).mono le_rfl fun x => by
      simp [binary_encoding_eq_sum]
  | succ n ih =>
    intro ι a b c ci ha hb hc hi
    have v : ∀ t, depends_on_one_coordinate fun x : ι ⊕ Bool → F => x (Sum.inr t) := fun t => depends_on_one_coordinate.exists_complex_lattice_realization _
    refine (((((joint_weight_filtration_ternary (v false) ((ha 0).exists_polynomial_lift_with_support Sum.inl) ((hb 0).exists_polynomial_lift_with_support Sum.inl)
      fun y p q => y = p + q).eve_100
      (joint_weight_filtration_ternary (v false) (v true) ((ha 0).exists_polynomial_lift_with_support Sum.inl) fun y z p => y = 0 → z = p)).eve_100
      ((joint_weight_filtration_ternary (v false) (v true) (hi.exists_polynomial_lift_with_support Sum.inl) fun y z i => y = 1 → z = i).eve_100
      (joint_weight_filtration_ternary ((hc 0).exists_polynomial_lift_with_support Sum.inl) (v false) (hi.exists_polynomial_lift_with_support Sum.inl) fun r y i => r = y + i))).eve_100
      (ih (fun i => (ha i.succ).exists_polynomial_lift_with_support Sum.inl) (fun i => (hb i.succ).exists_polynomial_lift_with_support Sum.inl)
        (fun i => (hc i.succ).exists_polynomial_lift_with_support Sum.inl) (v true))).elim
      (fun x t => cond t (if a x 0 = b x 0 then a x 0 else ci x) (a x 0 + b x 0))
      fun x u => ?_).mono
      (by simp; omega) fun _ => rfl
    have e : ∀ d : Fin (n + 1) → F, integral_field_realization_norm_of_coords d = (d 0).val + 2 * integral_field_realization_norm_of_coords fun i => d i.succ := fun d => by
      rw [binary_encoding_eq_sum, binary_encoding_eq_sum, Fin.sum_univ_succ, mul_sum]
      congr 1
      · simp
      · exact sum_congr rfl fun i _ => by rw [Fin.val_succ, pow_succ]; ring
    simp only [Sum.elim_inl, Sum.elim_inr, e (a x), e (b x), e (c x), funext_iff, Bool.forall_bool,
      cond]
    generalize (integral_field_realization_norm_of_coords fun i => a x i.succ) = A, (integral_field_realization_norm_of_coords fun i => b x i.succ) = B,
      (integral_field_realization_norm_of_coords fun i => c x i.succ) = C, a x 0 = p, b x 0 = q, c x 0 = r, ci x = i, u false = y,
      u true = z
    have k : ∀ p q i y z r : F, ((y = p + q ∧ (y = 0 → z = p)) ∧ (y = 1 → z = i) ∧ r = y + i) ↔
      (y = p + q ∧ z = if p = q then p else i) ∧ r = p + q + i := by decide
    have mul_106 : ∀ p q i : F,
        (if p = q then p else i).val * 2 + (p + q + i).val = p.val + q.val + i.val := by decide
    rw [k, and_assoc]
    refine and_congr_right fun h => ?_
    rw [h.2, ← (ZMod.val_injective _).eq_iff]
    have := mul_106 p q i; have := ZMod.val_lt r; have := ZMod.val_lt (p + q + i)
    omega

def matrix_reduction_of_auxiliary_bounds {J : Type} [Fintype J] (S : J → Prop) (t : ℕ) : ℕ :=
  #{j | S j ∧ (Fintype.equivFin J j : ℕ) < t}
lemma reduction_eq_filter_card {J : Type} [Fintype J] (S : J → Prop) : matrix_reduction_of_auxiliary_bounds S (card J) = #{j | S j} := by
  simp [matrix_reduction_of_auxiliary_bounds]

private lemma prefix_count_succ {J : Type} [Fintype J] (S : J → Prop) (t : Fin (card J)) :
    matrix_reduction_of_auxiliary_bounds S (t + 1) = matrix_reduction_of_auxiliary_bounds S t + if S ((Fintype.equivFin J).symm t) then 1 else 0 := by
  simp only [matrix_reduction_of_auxiliary_bounds, card_filter]
  rw [← Fintype.sum_ite_eq' ((Fintype.equivFin J).symm t) fun j => if S j then 1 else 0,
    ← sum_add_distrib]
  refine sum_congr rfl fun j _ => ?_
  rw [Equiv.eq_symm_apply, Fin.ext_iff]
  by_cases hS : S j <;> simp only [hS, true_and, false_and, ite_false] <;> split_ifs <;> omega

lemma joint_weight_of_coordinate_dependence {ι J : Type} [Fintype J] [Nonempty ι] {w : ℕ} {act : (ι → F) → J → F}
    {r : (ι → F) → Fin (card J + 1) → Fin w → F} (ha : ∀ j, depends_on_one_coordinate (act · j))
    (hr : ∀ t k, depends_on_one_coordinate (r · t k)) :
    joint_weight_filtration ((card J + 1) * (6 * w + 1)) fun x =>
      algebraic_independent_of_adjoin_eq_top (∀ t, integral_field_realization_norm_of_coords (r x t) = matrix_reduction_of_auxiliary_bounds (act x · = 1) t) := by
  refine growth_le_of_power_bound (joint_weight_filtration_congr (joint_weight_filtration_and (joint_weight_coordinate_test w (fun _ => depends_on_one_coordinate.const 0) (fun _ => depends_on_one_coordinate.const 0) (hr 0)
    (depends_on_one_coordinate.const 0)) (joint_weight_filtration_forall fun t : Fin (card J) => joint_weight_coordinate_test w (hr t.castSucc) (fun _ => depends_on_one_coordinate.const 0)
      (hr t.succ) (ha ((Fintype.equivFin J).symm t)))) fun x => indicator_congr ?_)
    (by simp only [Fintype.card_fin]; nlinarith)
  have n0 : ∀ m, integral_field_realization_norm_of_coords (fun _ : Fin m => (0 : F)) = 0 := fun m => by simp [binary_encoding_eq_sum]
  have wed_100 : ∀ a : F, a.val = if a = 1 then 1 else 0 := by decide
  simp only [n0, ZMod.val_zero, add_zero]
  have c0 : matrix_reduction_of_auxiliary_bounds (act x · = 1) 0 = 0 := by simp [matrix_reduction_of_auxiliary_bounds]
  constructor
  · exact fun h => ⟨(h 0).trans c0, fun t => by
      rw [h, h, Fin.val_succ, prefix_count_succ, Fin.val_castSucc, wed_100]; split_ifs <;> rfl⟩
  · rintro ⟨h0, h⟩ t
    induction t using Fin.induction with
    | zero => rw [h0]; exact c0.symm
    | succ t ih => rw [h t, ih, Fin.val_succ, prefix_count_succ, wed_100, Fin.val_castSucc]; split_ifs <;> rfl

lemma invariant_fiber_criterion {J ι A V : Type} [Fintype J] [Fintype A] [Fintype V] (nm : J → ι ⊕ A)
    (h : ∀ a, ∃ j, nm j = .inr a) (x : ι → V) (G : (J → V) → DifferentialHeightData) :
    ∑ u : J → V, algebraic_independent_of_adjoin_eq_top ((∀ j j', nm j = nm j' → u j = u j') ∧ ∀ j i, nm j = .inl i → u j = x i) *
      G u =
      ∑ a : A → V, G fun j => Sum.elim x a (nm j) := by
  choose n hn using h
  symm
  refine Fintype.sum_of_injective (fun a j => Sum.elim x a (nm j))
    (fun a b e => funext fun a' => ?_)
    _ _ (fun u hu => ?_) fun a => ?_
  · simpa [hn] using congrFun e (n a')
  · rw [indicator_eq_zero_of_not, zero_mul]
    rintro ⟨h1, h2⟩
    refine hu ⟨fun a => u (n a), funext fun j => ?_⟩
    rcases hj : nm j with i | a
    · simp [hj, h2 j i hj]
    · simp [hj, h1 _ _ ((hn a).trans hj.symm)]
  · rw [indicator_eq_one_of_true, one_mul]
    exact ⟨fun j j' e => by simp [e], fun j i e => by simp [e]⟩

private lemma exists_finite_constraint_representation {ι : Type} {s : ℕ} {Φ : (ι → F) → DifferentialHeightData} (h : differential_data_joint_weight_filtration s Φ) :
    ∃ (A C : Type) (_ : Fintype A) (_ : Fintype C) (arg : C → Fin 3 → ι ⊕ A)
      (rel : C → (Fin 3 → F) → SignType),
      card A ≤ s ∧ card C ≤ s ∧
      ∀ x, Φ x = ∑ a : A → F, ∏ c, ((rel c fun t => Sum.elim x a (arg c t) : SignType) : DifferentialHeightData) := by
  obtain ⟨A, C, _, _, arg, rel, h1, h2, h3⟩ := h
  refine ⟨A, C, _, _, fun c t => arg c (Sum.inl t),
    fun c => (rel c).elim id fun p => Empty.elim p.1,
    h1, h2, fun x => (h3 x).trans (sum_congr rfl fun a _ => prod_congr rfl fun c _ => ?_)⟩
  dsimp only
  rcases rel c with r | ⟨t, _⟩
  · rfl
  · exact Empty.elim t

private lemma exists_augmented_constraint_system {ι S : Type} [Fintype S] {s : ℕ} {Φ : (ι → F) → DifferentialHeightData} (h : differential_data_joint_weight_filtration s Φ)
    (hS : s + 1 ≤ card S) :
    ∃ (A : Type) (_ : Fintype A) (nm : S × Option (Fin 3) → ι ⊕ A)
      (rel : S → (Fin 3 → F) → SignType),
      card A ≤ s + 1 ∧ (∀ a, ∃ j, nm j = .inr a) ∧
      ∀ x, Φ x = ∑ a : A → F, ∏ c, ((rel c fun t => Sum.elim x a (nm (c, t)) : SignType) : DifferentialHeightData) := by
  obtain ⟨A, C, _, _, arg, rel, h1, h2, h3⟩ := exists_finite_constraint_representation h
  obtain ⟨e⟩ : Nonempty (A ⊕ Unit ↪ S) := Function.Embedding.nonempty_of_card_le (by simp; omega)
  obtain ⟨f⟩ : Nonempty (Option C ↪ S) := Function.Embedding.nonempty_of_card_le (by simp; omega)
  have hf : ∀ o, Function.invFun f (f o) = o := Function.leftInverse_invFun f.injective
  refine ⟨A ⊕ Unit, inferInstance, fun p => p.2.elim (Sum.inr (Function.invFun e p.1)) fun t =>
      (Function.invFun f p.1).elim (Sum.inr (Sum.inr ())) fun c => (arg c t).map id Sum.inl,
    fun c => if c ∈ Set.range f then
      (Function.invFun f c).elim (fun v => if v 0 = 0 then 1 else 0) rel
      else fun _ => 1, by simp; omega,
    fun a => ⟨(e a, none), by simp [Function.leftInverse_invFun e.injective a]⟩, fun x => ?_⟩
  rw [h3, sum_pi_sum_type_mul]
  refine sum_congr rfl fun a _ =>
    Eq.trans ?_ (Fintype.sum_eq_single (fun _ => 0) fun b hb => ?_).symm
  · rw [← prod_subset (subset_univ (univ.map f)) fun c _ hc => ?_, prod_map, Fintype.prod_option]
    · simp [hf, Sum.elim_map]
    · have : c ∉ Set.range f := by simpa using hc
      simp [this]
  · have : b () ≠ 0 := fun h => hb (funext fun _ => h)
    exact prod_eq_zero (mem_univ (f none)) (by simp [hf, this])

private lemma projection_code_eq {G Q P A K : Type} (code : (G × P) ⊕ A ↪ (K → F)) (nm : G × Q → (G × P) ⊕ A)
    (u : G × Q → F) (x : G × P → F) :
    (∀ g j g' j', code (Sum.elim (fun q => nm (g, q)) (fun p => .inl (g, p)) j) =
        code (Sum.elim (fun q => nm (g', q)) (fun p => .inl (g', p)) j') →
      (fun _ : Unit => Sum.elim (fun q => u (g, q)) (fun p => x (g, p)) j) =
        fun _ => Sum.elim (fun q => u (g', q)) (fun p => x (g', p)) j') ↔
    (∀ j j', nm j = nm j' → u j = u j') ∧ ∀ j i, nm j = .inl i → u j = x i := by
  simp only [code.injective.eq_iff, funext_iff, forall_const]
  refine ⟨fun h => ⟨fun j j' e => h j.1 (Sum.inl j.2) j'.1 (Sum.inl j'.2) e,
    fun j i e => h j.1 (Sum.inl j.2) i.1 (Sum.inr i.2) e⟩, ?_⟩
  rintro ⟨h1, h2⟩ g (q | p) g' (q' | p') e
  · exact h1 _ _ e
  · exact h2 _ _ e
  · exact (h2 _ _ e.symm).symm
  · exact congrArg x (Sum.inl_injective e)

private lemma sign_product_identity (ρ : (Fin 3 → F) → SignType) (y : Fin 3 → F) :
    ∏ abs_sum_le_of_forall_le : (Fin 3 → F) × SignType, (if (algebraic_independent_of_adjoin_eq_top (ρ abs_sum_le_of_forall_le.1 = abs_sum_le_of_forall_le.2) : F) = 1 then
      ((if y = abs_sum_le_of_forall_le.1 then abs_sum_le_of_forall_le.2 else 1 : SignType) : DifferentialHeightData) else 1) = (ρ y : DifferentialHeightData) := by
  rw [Fintype.prod_prod_type, Fintype.prod_eq_single y fun v wed_100 =>
      prod_eq_one fun sg _ => by simp [Ne.symm wed_100],
    Fintype.prod_eq_single (ρ y) fun sg hsg => by simp [algebraic_independent_of_adjoin_eq_top, Ne.symm hsg]]
  simp [algebraic_independent_of_adjoin_eq_top]

theorem finite_configuration_condition_holds_2 : finite_configuration_condition_3 := finite_configuration_condition_holds
theorem coordinate_field_cons : finite_pair_condition_1 := finite_pair_condition_holds
theorem equivariant_level_comparison_1 : EquivariantLevelComparison := fun ι J Kv _ _ σ n act val out blo_104 ha wed_100 ho => by
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · exact joint_weight_filtration_congr joint_weight_filtration_one fun x => by simp
  have : Nonempty (Fin n) := ⟨⟨0, hn⟩⟩
  set e := Fintype.equivFin J
  have matrix_transform_bound_mono_1 : ∀ {α β γ : Type} {f f' : α → γ} {g g' : β → γ},
      Sum.elim f g = Sum.elim f' g' ↔ f = f' ∧ g = g' :=
    ⟨fun h => ⟨funext fun a => congrFun h (Sum.inl a), funext fun b => congrFun h (Sum.inr b)⟩,
      fun ⟨h1, h2⟩ => h1 ▸ h2 ▸ rfl⟩
  have h2 := Nat.one_le_two_pow (n := σ)
  have hN : card J < 2 ^ (σ + 1) := by rw [pow_succ]; omega
  have combine_arithmetic_bounds : ∀ i : Fin n, (i : ℕ) < 2 ^ (σ + 1) := fun i => by have := i.isLt; rw [pow_succ]; omega
  have hl : ∀ j, (e j : ℕ) + 1 < 2 ^ (σ + 1) := fun j => by have := (e j).isLt; omega
  have h_loc_8079 : ∀ {m}, m < 2 ^ (σ + 1) → integral_field_realization_norm_of_coords (valuation_nat_cast_eq_one_of_ne_zero (σ + 1) m) = m := decode_encode_of_lt_two_pow
  have sub_mem_of_equal_images : ∀ {m m'}, m < 2 ^ (σ + 1) → m' < 2 ^ (σ + 1) → valuation_nat_cast_eq_one_of_ne_zero (σ + 1) m = valuation_nat_cast_eq_one_of_ne_zero (σ + 1) m' →
      m = m' := fun h h' e => (h_loc_8079 h).symm.trans ((congrArg integral_field_realization_norm_of_coords e).trans (h_loc_8079 h'))
  have valuation_eigenvalue_ne_zero : ∀ j, valuation_nat_cast_eq_one_of_ne_zero (σ + 1) (e j + 1) ≠ 0 := fun j h => by
    have := congrArg integral_field_realization_norm_of_coords h; rw [h_loc_8079 (hl j)] at this; simp [binary_encoding_eq_sum] at this
  have scaled_corrections_mem_valuation_subring := joint_weight_of_coordinate_dependence (ι := ι ⊕ ((Fin (card J + 1) × Fin (σ + 1)) ⊕ Fin n)) (w := σ + 1)
    (fun j => (ha j).exists_polynomial_lift_with_support Sum.inl) fun t k => depends_on_one_coordinate.exists_complex_lattice_realization (Sum.inr (Sum.inl (t, k)))
  have BinaryPolynomial_1 := joint_weight_filtration_forall fun i : Fin n => h_arg_4220.carry_predicate_weight_bound (σ + 1)
    (ι := ι ⊕ ((Fin (card J + 1) × Fin (σ + 1)) ⊕ Fin n)) (fun k => depends_on_one_coordinate.const (valuation_nat_cast_eq_one_of_ne_zero (σ + 1) i k))
    (fun k => depends_on_one_coordinate.exists_complex_lattice_realization (Sum.inr (Sum.inl (Fin.last _, k)))) (depends_on_one_coordinate.const 0)
    (depends_on_one_coordinate.exists_complex_lattice_realization (Sum.inr (Sum.inr i)))
  have finite_place_chordal_distance_properties := joint_weight_filtration_forall fun p : Fin n × Kv =>
    joint_weight_filtration_ternary (ι := ι ⊕ ((Fin (card J + 1) × Fin (σ + 1)) ⊕ Fin n))
    (depends_on_one_coordinate.exists_complex_lattice_realization (Sum.inr (Sum.inr p.1))) ((ho p.1 p.2).exists_polynomial_lift_with_support Sum.inl) (depends_on_one_coordinate.exists_complex_lattice_realization (Sum.inr (Sum.inr p.1)))
    fun f o _ => f ≠ 1 → o = 0
  refine growth_le_of_power_bound ((((scaled_corrections_mem_valuation_subring.eve_100 BinaryPolynomial_1).eve_100 finite_place_chordal_distance_properties).eve_100
    (finite_pair_condition_holds _ (J ⊕ Fin n) (Fin (σ + 1) ⊕ Fin (σ + 1)) Kv σ
      (fun y => Sum.elim (fun j => Sum.elim (fun k => y (Sum.inr (Sum.inl ((e j).castSucc, k))))
        (if act (fun i => y (Sum.inl i)) j = 1 then 0 else valuation_nat_cast_eq_one_of_ne_zero (σ + 1) (e j + 1)))
        fun i : Fin n => Sum.elim (valuation_nat_cast_eq_one_of_ne_zero (σ + 1) i) 0)
      (fun y => Sum.elim (val fun i => y (Sum.inl i)) (out fun i => y (Sum.inl i)))
      (by simpa using blo_104) (by
        rintro (j | i) (k | k)
        exacts [depends_on_one_coordinate.exists_complex_lattice_realization _, ((ha j).exists_polynomial_lift_with_support Sum.inl).map fun a =>
          (if a = 1 then 0 else valuation_nat_cast_eq_one_of_ne_zero (σ + 1) (e j + 1)) k, depends_on_one_coordinate.const _, depends_on_one_coordinate.const _])
      (by rintro (j | i) k; exacts [(wed_100 j k).exists_polynomial_lift_with_support _, (ho i k).exists_polynomial_lift_with_support _]))).elim
    (fun x => Sum.elim (fun p => valuation_nat_cast_eq_one_of_ne_zero (σ + 1) (matrix_reduction_of_auxiliary_bounds (act x · = 1) p.1) p.2) fun i : Fin n =>
      algebraic_independent_of_adjoin_eq_top ((i : ℕ) < matrix_reduction_of_auxiliary_bounds (act x · = 1) (card J))) fun x b => ?_) ?_
  · obtain ⟨r, fl, rfl⟩ : ∃ r fl, b = Sum.elim r fl := ⟨_, _, (Sum.elim_comp_inl_inr b).symm⟩
    simp only [Sum.elim_inl, Sum.elim_inr, zero_ne_one, and_false, or_false, Prod.forall, matrix_transform_bound_mono_1]
    have cl : ∀ t, matrix_reduction_of_auxiliary_bounds (act x · = 1) t < 2 ^ (σ + 1) := fun t => (card_le_univ _).trans_lt hN
    have h_loc_17474 : ∀ j, exi_111 (act x · = 1) j = matrix_reduction_of_auxiliary_bounds (act x · = 1) (e j) := fun j => rfl
    constructor
    · rintro ⟨⟨⟨h1, h2⟩, h3⟩, h4⟩
      have hr : r = fun p => valuation_nat_cast_eq_one_of_ne_zero (σ + 1) (matrix_reduction_of_auxiliary_bounds (act x · = 1) p.1) p.2 := funext fun p =>
        congrFun (binary_encoding_injective ((h1 p.1).trans (h_loc_8079 (cl _)).symm)) p.2
      have hfl : fl = fun i : Fin n => algebraic_independent_of_adjoin_eq_top ((i : ℕ) < matrix_reduction_of_auxiliary_bounds (act x · = 1) (card J)) :=
        funext fun i => by rw [eq_indicator_iff_1, h2, h1, h_loc_8079 (combine_arithmetic_bounds i), Fin.val_last]
      refine ⟨⟨hr, hfl⟩, fun i => ?_⟩
      by_cases hi : (i : ℕ) < matrix_reduction_of_auxiliary_bounds (act x · = 1) (card J)
      · obtain ⟨j, hS, hj⟩ := exists_index_of_rank_lt_card (by rwa [reduction_eq_filter_card] at hi)
        have := h4 (Sum.inl j) (Sum.inr i) (by simp [hS, hr, ← hj, h_loc_17474])
        rw [← hj, functional_apply_of_mem (S := (act x · = 1)) hS]; exact this.symm
      · rw [lie_functional_eq_zero_of_card_le (by rw [← reduction_eq_filter_card]; exact not_lt.1 hi)]
        exact funext fun k => h3 i k (by simp [hfl, hi])
    · rintro ⟨⟨rfl, rfl⟩, ho⟩
      dsimp only
      refine ⟨⟨⟨fun t => h_loc_8079 (cl _), fun i => ?_⟩, fun i k h => ?_⟩, ?_⟩
      · rw [h_loc_8079 (combine_arithmetic_bounds i), h_loc_8079 (cl _), Fin.val_last]; exact eq_indicator_iff_1.1 rfl
      · rw [ho i, lie_functional_eq_zero_of_card_le (by rw [← reduction_eq_filter_card]; exact not_lt.1 fun hi => h (by simp [hi]))]; rfl
      rintro (j | i) (j' | i') he <;> simp only [Sum.elim_inl, Sum.elim_inr, matrix_transform_bound_mono_1] at he ⊢
      · by_cases hS : act x j = 1 <;> by_cases hS' : act x j' = 1 <;>
          simp only [hS, hS', ite_true, ite_false] at he
        · obtain rfl := index_eq_of_minor_eq (S := (act x · = 1)) hS hS' (sub_mem_of_equal_images (cl _) (cl _) he.1); rfl
        · exact absurd he.2.symm (valuation_eigenvalue_ne_zero j')
        · exact absurd he.2 (valuation_eigenvalue_ne_zero j)
        · obtain rfl := e.injective (Fin.ext (by simpa using sub_mem_of_equal_images (hl j) (hl j') he.2)); rfl
      · have hS : act x j = 1 := by by_contra hS; simp [hS] at he; exact valuation_eigenvalue_ne_zero j he.2
        rw [ho, ← sub_mem_of_equal_images (cl _) (combine_arithmetic_bounds i') (by simpa [hS] using he.1), ← h_loc_17474,
          functional_apply_of_mem (S := (act x · = 1)) hS]
      · have hS : act x j' = 1 := by by_contra hS; simp [hS] at he; exact valuation_eigenvalue_ne_zero j' he.2.symm
        rw [ho, sub_mem_of_equal_images (combine_arithmetic_bounds i) (cl _) (by simpa [hS] using he.1), ← h_loc_17474,
          functional_apply_of_mem (S := (act x · = 1)) hS]
      · rw [Fin.ext (sub_mem_of_equal_images (combine_arithmetic_bounds i) (combine_arithmetic_bounds i') he.1)]
  · have hQ : 1 ≤ (σ + 1) ^ 2 := Nat.one_le_pow _ _ (by omega)
    have hs : (card J + 1) * (σ + 1) + n + (card J + 1) * (6 * (σ + 1) + 1) +
        n * (5 * (σ + 1) + 1) + n * card Kv ≤ 20 * ((card J + n) * (card Kv + σ + 1)) := by
      nlinarith [Nat.mul_le_mul_right σ hn, Nat.mul_le_mul_right (card Kv) hn]
    have hb : 1000 * (card J + n) * (2 * (σ + 1) + card Kv + 1) * (σ + 1) ^ 2 ≤
        1000 * (card J + n) * (3 * (card Kv + σ + 1)) * (σ + 1) ^ 2 := by gcongr; omega
    have hP : (card J + n) * (card Kv + σ + 1) ≤ (card J + n) * (card Kv + σ + 1) * (σ + 1) ^ 2 :=
      Nat.le_mul_of_pos_right _ hQ
    simp only [Fintype.card_sum, Fintype.card_prod, Fintype.card_fin]
    nlinarith [Nat.zero_le ((card J + n) * (card Kv + σ + 1) * (σ + 1) ^ 2)]
theorem finite_family_condition_holds_4 : real_matrix_finite_family_condition := fun P _ T s σ hσ hT => by
  have hsg : Fintype.card SignType = 3 := rfl
  obtain ⟨h_loc_4207, hc1, nor_101⟩ := finite_configuration_condition_holds_1 (((Fin T ⊕ ((Fin (s + 1) × (Fin 3 → F) × SignType) ⊕
      (((Fin (s + 1) × Option (Fin 3)) ⊕ P) × Fin (σ + T)))) ⊕ P) ⊕ (Fin (s + 1) × Option (Fin 3)))
    _ (Fin (σ + T)) Unit (σ + 2) T (fun i => Sum.inl (Sum.inl (Sum.inl i)))
    (fun w j k => w (Sum.inl (Sum.inl (Sum.inr (Sum.inr (j, k))))))
    (fun w j _ => Sum.elim (fun q => w (Sum.inr q)) (fun p => w (Sum.inl (Sum.inr p))) j)
    (by simp [pow_add]; omega) (fun _ _ => depends_on_one_coordinate.exists_complex_lattice_realization _) fun j _ => by cases j <;> exact depends_on_one_coordinate.exists_complex_lattice_realization _
  refine ⟨_, inferInstance, _, ?_, valuation_exponent_laws.mono (valuation_exponent_laws.sum (valuation_exponent_laws.mul hc1 (valuation_exponent_laws.loc (joint_weight_filtration_prod fun i =>
    joint_weight_filtration_prod fun abs_sum_le_of_forall_le : (Fin 3 → F) × SignType => joint_weight_filtration_of_relation (depends_on_one_coordinate.exists_complex_lattice_realization (Sum.inl (Sum.inl (Sum.inr
      (Sum.inl (i, abs_sum_le_of_forall_le)))))) (Sum.elim (fun t => Sum.inr (i, some t)) fun _ => Sum.inr (i, none))
      (Sum.inl fun y => if y = abs_sum_le_of_forall_le.1 then abs_sum_le_of_forall_le.2 else 1))))) ?_, fun Φ hΦ => ?_⟩
  · simp only [Fintype.card_sum, Fintype.card_prod, Fintype.card_fin, Fintype.card_option,
      Fintype.card_fun, ZMod.card, hsg]
    nlinarith [Nat.mul_le_mul_left (σ + T) (show 1 ≤ s + card P + 1 by omega)]
  · have hX : 1 ≤ (σ + T + 1) ^ 3 := Nat.one_le_pow _ _ (by omega)
    have constraint_indicator_product : 1000 * ((s + 1) * 4 + card P) * (σ + T + 2) * (σ + T + 3) ^ 2 ≤
        72000 * ((s + card P + 1) * (σ + T + 1) ^ 3) :=
      calc _ ≤ 1000 * (4 * (s + card P + 1)) * (2 * (σ + T + 1)) * (3 * (σ + T + 1)) ^ 2 := by
            gcongr <;> omega
        _ = _ := by ring
    have joint_observable_filtration : s + 1 ≤ (s + card P + 1) * (σ + T + 1) ^ 3 :=
      le_trans (by omega) (Nat.le_mul_of_pos_right _ hX)
    simp only [Fintype.card_sum, Fintype.card_prod, Fintype.card_fin, Fintype.card_option,
      Fintype.card_fun, ZMod.card, Fintype.card_unit, hsg]
    nlinarith [Nat.zero_le ((s + card P + 1) * (σ + T + 1) ^ 3)]
  obtain ⟨A, _, nm, rel, hA, hnm, h_loc_7179⟩ := exists_augmented_constraint_system (S := modular_matrix_space T × Fin (s + 1)) hΦ (by
    simp only [Fintype.card_prod, Fintype.card_fin, Fintype.card_fun, ZMod.card]
    nlinarith [Nat.one_le_two_pow (n := T)])
  obtain ⟨code⟩ : Nonempty ((modular_matrix_space T × P) ⊕ A ↪ modular_matrix_space (σ + T)) :=
    Function.Embedding.nonempty_of_card_le (by
      simp only [Fintype.card_sum, Fintype.card_prod, Fintype.card_fun, ZMod.card, Fintype.card_fin,
        pow_add]
      nlinarith [Nat.one_le_two_pow (n := T),
        Nat.mul_le_mul_left (2 ^ T) (show card P + s + 1 ≤ 2 ^ σ by omega)])
  refine ⟨fun g => Sum.elim (fun i => g i) (Sum.elim
    (fun q => (algebraic_independent_of_adjoin_eq_top (rel (g, q.1) q.2.1 = q.2.2) : F)) fun q =>
      code (Sum.elim (fun o => nm ((g, o.1), o.2)) (fun p => Sum.inl (g, p)) q.1) q.2),
    fun x => ?_⟩
  rw [h_loc_7179]
  refine Eq.trans ?_ (invariant_fiber_criterion
    (fun p : modular_matrix_space T × (Fin (s + 1) × Option (Fin 3)) => nm ((p.1, p.2.1), p.2.2))
    (fun a => let ⟨j, hj⟩ := hnm a; ⟨(j.1.1, j.1.2, j.2), hj⟩) (fun p => x p.1 p.2) fun u =>
      ∏ c : modular_matrix_space T × Fin (s + 1), ((rel c fun t => u (c.1, c.2, t) : SignType) : DifferentialHeightData))
  rw [← sum_curry_eq_sum]
  refine sum_congr rfl fun u _ => ?_
  rw [nor_101 _ ?_, show ∀ f : modular_matrix_space T × Fin (s + 1) → DifferentialHeightData, ∏ c, f c = ∏ g, ∏ i, f (g, i) from
    fun f => Fintype.prod_prod_type f]
  · exact congrArg₂ (· * ·) (indicator_congr (projection_code_eq code
      (fun p : modular_matrix_space T × (Fin (s + 1) × Option (Fin 3)) => nm ((p.1, p.2.1), p.2.2)) u
      fun p => x p.1 p.2)) (prod_congr rfl fun g _ => prod_congr rfl fun i _ => sign_product_identity _ _)
  · exact fun g i => rfl
theorem exists_nonzero_twisted_power_sum : ValuationExponentLaws := valuation_exponent_laws

end
end Ari_102.PolynomialEliminationData
