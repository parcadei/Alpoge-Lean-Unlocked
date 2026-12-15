module

public import P.ProjectiveGeneratorsTrdegBound_M88508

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
variable {ι : Type} {s b T : ℕ}

def finite_family_size_bound_1 (s b : ℕ) : ℕ := 24000 * (s + 2 ^ b) * (b + 1) ^ 3

lemma coprime_log_growth_estimate (J : Type) [Fintype J] {m : ℕ} (hm : 0 < m) :
    ∃ (n : ℕ) (grp : J → Fin n), n * m ≤ card J + m ∧ ∀ i, card {j // grp j = i} ≤ m := by
  have hn : card J ≤ (card J / m + 1) * m := by
    rw [mul_comm]; exact (Nat.lt_mul_div_succ _ hm).le
  obtain ⟨e⟩ := Function.Embedding.nonempty_of_card_le (α := J) (β := Fin (card J / m + 1) × Fin m) (by simpa)
  refine ⟨_, fun j => (e j).1, ?_, fun i => ?_⟩
  · have := Nat.div_mul_le_self (card J) m
    rw [add_mul, one_mul]; omega
  · have inj : Function.Injective fun j : {j // (e j).1 = i} => (e j.1).2 := fun j j' h =>
      Subtype.ext (e.injective (Prod.ext (j.2.trans j'.2.symm) h))
    simpa using Fintype.card_le_of_injective _ inj

lemma finite_coordinate_encoding [Val] [Nonempty ι] {J K1 K2 : Type} [Fintype J] [Fintype K1] [Fintype K2] (blo_104 : card J ≤ s)
    (h1 : card K1 = b) (h2 : card K2 = b + 2) {a : (ι → F) → J → K1 → F} {o : (ι → F) → J → K2 → F}
    (G : (K1 → F) → K2 → F) (ha : ∀ j k, depends_on_one_coordinate (a · j k)) (ho : ∀ j k, depends_on_one_coordinate (o · j k)) :
    joint_weight_filtration (finite_family_size_bound_1 s b) fun x => algebraic_independent_of_adjoin_eq_top (∀ j, o x j = G (a x j)) := by
  obtain ⟨n, grp, hn, hg⟩ := coprime_log_growth_estimate J (m := 2 ^ b) (by positivity)
  have one : ∀ i : Fin n, joint_weight_filtration (24000 * 2 ^ b * (b + 1) ^ 3) fun x =>
      algebraic_independent_of_adjoin_eq_top (∀ j : {j // grp j = i}, o x j.1 = G (a x j.1)) := fun i => by
    have hi := hg i
    refine growth_le_of_power_bound (coordinate_dependence_card_bound (J := {j // grp j = i}) (σ := b + 1) (g := fun _ => G)
      (a := fun x j => a x j.1) (o := fun x j => o x j.1)
      (by rw [h1, pow_succ]; omega) (fun j => ha j.1) (fun j => ho j.1) fun _ _ => depends_on_one_coordinate.const _) ?_
    rw [h1, h2]
    calc _ ≤ 1000 * (2 * 2 ^ b) * (3 * (b + 1)) * (2 * (b + 1)) ^ 2 := by gcongr <;> omega
      _ = _ := by ring
  refine (joint_weight_filtration_forall one).mono ?_ fun x => indicator_congr ⟨fun H j => H _ ⟨j, rfl⟩, fun H _ j => H j.1⟩
  rw [Fintype.card_fin, finite_family_size_bound_1]
  calc _ = 24000 * (n * 2 ^ b) * (b + 1) ^ 3 := by ring
    _ ≤ _ := by gcongr; omega

structure Val.SignExponentEncoding (W V : Val) {K : Type} (dec : (K → F) → SignType × ℤ) (enc : SignType × ℤ → K → F) : Prop where
  is_unit_of_invertible_change : ∀ t, W.BaseChangeCompatibility (V.var t) dec
  decode_encode_list : ∀ t v, dec (enc (V.φ t v)) = V.φ t v

section
variable {V W : Val} {K N : Type} {dec : (K → F) → SignType × ℤ} {enc : SignType × ℤ → K → F}

def extended_column (nm : V.WeightedColumnData → N → F) (f : @padic_presentation_condition V) (v : @ConjugateIntegralOrder V → F) : N ⊕ Fin V.a → F :=
  f.elim (fun _ => 0) fun c => Sum.elim (nm c.1) fun k => c.2.2 k (v (.inr k))

def encoded_label [Nonempty V.WeightedColumnData] (nm : V.WeightedColumnData → N → F) (enc : SignType × ℤ → K → F) (tag : N ⊕ Fin V.a → F) : K → F :=
  enc (V.φ (Function.invFun nm fun k => tag (.inl k)) fun k => tag (.inr k))

def presentation_differential_height (dec : (K → F) → SignType × ℤ) (f : @padic_presentation_condition V) (v : @ConjugateIntegralOrder V → F) (o : K → F) : DifferentialHeightData :=
  f.elim (fun s => (s fun t => v (.inl t) : SignType)) fun c =>
    if c.2.1 (v (.inl 0)) = 1 then mono (V.var c.1) (dec o) else 1

lemma decode_encode_eq_eval [Nonempty V.WeightedColumnData] (h : W.SignExponentEncoding V dec enc) {nm : V.WeightedColumnData → N → F} (hn : nm.Injective)
    (f : @padic_presentation_condition V) (v : @ConjugateIntegralOrder V → F) : presentation_differential_height dec f v (encoded_label nm enc (extended_column nm f v)) = @padic_presentation_condition.ev V f v := by
  rcases f with s | c
  · rfl
  · simp only [presentation_differential_height, encoded_label, extended_column, padic_presentation_condition.ev, Sum.elim_inr, Sum.elim_inl, h.decode_encode_list]
    rw [Function.leftInverse_invFun hn c.1]

lemma encoded_coordinate_depends_on_one [Nonempty ι] (nm : V.WeightedColumnData → N → F) (f : @padic_presentation_condition V) (arg : @ConjugateIntegralOrder V → ι) (k) :
    depends_on_one_coordinate fun x : ι → F => extended_column nm f (fun t => x (arg t)) k := by
  rcases f with s | c
  · exact depends_on_one_coordinate.const _
  · rcases k with k | k
    exacts [depends_on_one_coordinate.const _, (depends_on_one_coordinate.exists_complex_lattice_realization _).map (c.2.2 k)]

lemma decoder_mem_weight_filtration (h : W.SignExponentEncoding V dec enc) (f : @padic_presentation_condition V) (arg : @ConjugateIntegralOrder V → ι) (o : K → ι) :
    @joint_weight_filtration W ι 10 fun x => presentation_differential_height dec f (fun t => x (arg t)) fun k => x (o k) := by
  have : Nonempty ι := ⟨arg (.inl 0)⟩
  rcases f with s | c
  · refine (joint_weight_filtration.val (depends_on_one_coordinate.exists_complex_lattice_realization (arg (.inl 0))) (depends_on_one_coordinate.exists_complex_lattice_realization (arg (.inl 1))) (depends_on_one_coordinate.exists_complex_lattice_realization (arg (.inl 2)))
      fun p q r => (s ![p, q, r] : SignType)).mono (by omega) fun x => ?_
    simp only [presentation_differential_height, Sum.elim_inl]
    congr 2; funext t; fin_cases t <;> rfl
  · exact finite_configuration_condition_holds_2 _ 1 _ _ ((depends_on_one_coordinate.exists_complex_lattice_realization (arg (.inl 0))).map c.2.1) (joint_weight_filtration.exists_integral_matrix_of_real_roots (h.is_unit_of_invertible_change c.1) fun k => depends_on_one_coordinate.exists_complex_lattice_realization (o k))

lemma exists_bounded_coordinate_encoding [Fintype K] [Fintype N] [Nonempty V.WeightedColumnData] (h : W.SignExponentEncoding V dec enc) {nm : V.WeightedColumnData → N → F}
    (hn : nm.Injective) (h1 : card N + V.a = b) (h2 : card K = b + 2) {C : Type} [Fintype C] (hC : card C ≤ s)
    (arg : C → @ConjugateIntegralOrder V → ι) (rel : C → @padic_presentation_condition V) :
    @joint_weight_filtration W ι (s * (b + 12) + finite_family_size_bound_1 s b) fun x => ∏ c, @padic_presentation_condition.ev V (rel c) fun t => x (arg c t) := by
  rcases isEmpty_or_nonempty C with _ | ⟨⟨c₀⟩⟩
  · exact joint_weight_filtration_congr joint_weight_filtration_one fun x => by simp
  have : Nonempty ι := ⟨arg c₀ (.inl 0)⟩
  have bounded_height_family_estimate := @finite_coordinate_encoding (ι ⊕ C × K) s b W _ C (N ⊕ Fin V.a) K _ _ _ hC (by simpa using h1) h2
    (fun x c => extended_column nm (rel c) fun t => x (.inl (arg c t))) (fun x c k => x (.inr (c, k))) (encoded_label nm enc)
    (fun c => encoded_coordinate_depends_on_one (ι := ι ⊕ C × K) nm (rel c) fun t => .inl (arg c t)) fun _ _ => depends_on_one_coordinate.exists_complex_lattice_realization _
  have read := joint_weight_filtration_prod fun c => decoder_mem_weight_filtration (ι := ι ⊕ C × K) h (rel c) (fun t => .inl (arg c t)) fun k => .inr (c, k)
  refine (joint_weight_sum (bounded_height_family_estimate.mul read)).mono ?_ fun x => ?_
  · rw [Fintype.card_prod, h2]
    calc _ = card C * (b + 12) + finite_family_size_bound_1 s b := by ring
      _ ≤ _ := by gcongr
  · simp only [Sum.elim_inl, Sum.elim_inr]
    let code : C × K → F := fun p => encoded_label nm enc (extended_column nm (rel p.1) fun t => x (arg p.1 t)) p.2
    have h_loc_15582 : ∀ u : C × K → F, (∀ c, (fun k => u (c, k)) =
        encoded_label nm enc (extended_column nm (rel c) fun t => x (arg c t))) ↔ u = code := fun u => by
      simp only [funext_iff, Prod.forall, code]
    simp only [h_loc_15582]
    rw [sum_indicator_eq_mul code fun u => ∏ c, presentation_differential_height dec (rel c) (fun t => x (arg c t)) fun k => u (c, k)]
    exact prod_congr rfl fun c _ => decode_encode_eq_eval h hn _ _

lemma valuation_exponents_transfer [Fintype K] [Fintype N] [Nonempty V.WeightedColumnData] (h : W.SignExponentEncoding V dec enc) {nm : V.WeightedColumnData → N → F}
    (hn : nm.Injective) (h1 : card N + V.a = b) (h2 : card K = b + 2) {Θ : (modular_matrix_space T → ι → F) → DifferentialHeightData}
    (H : @has_prescribed_valuation_exponents V _ _ s Θ) : @has_prescribed_valuation_exponents W _ _ (s * (b + 13) + finite_family_size_bound_1 s b) Θ := by
  obtain ⟨A, C, _, _, arg, rel, hA, hC, e⟩ := H
  refine prescribed_exponents_mono_congr (prescribed_exponents_sum (prescribed_exponents_of_prefix_permutation (exists_bounded_coordinate_encoding h hn h1 h2 hC arg rel))) ?_ fun x => e x
  rw [show s * (b + 13) = s + s * (b + 12) by ring]; omega

lemma exists_reindex_disjoint_dependencies [Nonempty V.WeightedColumnData] (h : card V.WeightedColumnData * 2 ^ V.a ≤ 2 ^ b) :
    V.a ≤ b ∧ ∃ nm : V.WeightedColumnData → Fin (b - V.a) → F, nm.Injective := by
  have hp : 0 < card V.WeightedColumnData := Fintype.card_pos
  have ha : V.a ≤ b := (Nat.pow_le_pow_iff_right one_lt_two).1 ((Nat.le_mul_of_pos_left _ hp).trans h)
  have hc : card V.WeightedColumnData ≤ 2 ^ (b - V.a) := by
    refine Nat.le_of_mul_le_mul_right (h.trans_eq ?_) (by positivity : 0 < 2 ^ V.a)
    rw [← pow_add, Nat.sub_add_cancel ha]
  obtain ⟨e⟩ := Function.Embedding.nonempty_of_card_le (α := V.WeightedColumnData) (β := Fin (b - V.a) → F) (by simpa using hc)
  exact ⟨ha, e, e.injective⟩

theorem differential_height_family_condition.finite_family_transfer [Fintype K] (h : W.SignExponentEncoding V dec enc) (h1 : card V.WeightedColumnData * 2 ^ V.a ≤ 2 ^ b)
    (h2 : card K = b + 2) {α : ℕ} {I : Type} {Φ : I → (modular_matrix_space T → ι → F) → DifferentialHeightData} (H : @differential_height_family_condition V _ _ _ s α Φ) :
    @differential_height_family_condition W _ _ _ (10 ^ 5 * (s + 2 ^ b) * (b + 1) ^ 3) α Φ := by
  obtain ⟨D, _, Θ, d, hD, hΘ, e⟩ := H
  refine ⟨D, _, Θ, d, hD, ?_, e⟩
  have size : s * (b + 13) + finite_family_size_bound_1 s b ≤ 10 ^ 5 * (s + 2 ^ b) * (b + 1) ^ 3 := by
    have hb : b + 1 ≤ (b + 1) ^ 3 := Nat.le_self_pow (by omega) _
    have : s * (b + 13) ≤ (s + 2 ^ b) * (13 * (b + 1) ^ 3) := Nat.mul_le_mul (by omega) (by omega)
    rw [finite_family_size_bound_1]; nlinarith [Nat.zero_le ((s + 2 ^ b) * (b + 1) ^ 3)]
  rcases isEmpty_or_nonempty V.WeightedColumnData with hE | _
  · refine prescribed_exponents_mono_congr (has_prescribed_valuation_exponents.lift' (V := V) (V' := W) (fun t => hE.elim t) hΘ) (le_trans ?_ size) fun _ => rfl
    nlinarith [Nat.zero_le (finite_family_size_bound_1 s b), Nat.zero_le (s * b)]
  · obtain ⟨ha, nm, hn⟩ := exists_reindex_disjoint_dependencies h1
    exact prescribed_exponents_mono_congr (valuation_exponents_transfer h hn (by simp; omega) h2 hΘ) size fun _ => rfl
end

def signed_integer_vector (b D : ℕ) (p : SignType × ℤ) : Fin (b + 2) → F :=
  Fin.cons (if p.1 = 0 then 0 else 1) (Fin.cons (if p.1 = 1 then 0 else 1) (valuation_nat_cast_eq_one_of_ne_zero b (p.2 + D).toNat))

lemma shifted_coordinate_norm_identity {D : ℕ} (hD : 2 * D < 2 ^ b) {p : SignType × ℤ} (hp : |p.2| ≤ D) :
    ((if signed_integer_vector b D p 0 = 0 then 0 else if signed_integer_vector b D p 1 = 0 then 1 else -1 : SignType),
      (integral_field_realization_norm_of_coords (fun k : Fin b => signed_integer_vector b D p k.succ.succ) : ℤ) - D) = p := by
  obtain ⟨σ, h⟩ := p
  have hh := abs_le.1 hp
  have e1 : signed_integer_vector b D (σ, h) 1 = if σ = 1 then 0 else 1 := rfl
  refine Prod.ext ?_ ?_
  · rw [e1]; rcases σ with _ | _ | _ <;> simp [signed_integer_vector]
  · simp only [signed_integer_vector, Fin.cons_succ]
    rw [decode_encode_of_lt_two_pow (by simp only at hh; omega)]
    simp only at hh; omega

end
end Ari_102.PolynomialEliminationData
