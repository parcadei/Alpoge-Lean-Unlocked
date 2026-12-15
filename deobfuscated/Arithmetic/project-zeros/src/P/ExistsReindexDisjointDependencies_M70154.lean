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
  let e := Fintype.equivFin J
  refine ⟨card J / m + 1, fun j => ⟨(e j : ℕ) / m, Nat.lt_succ_of_le (Nat.div_le_div_right (e j).2.le)⟩,
    ?_, fun i => ?_⟩
  · rw [add_mul, one_mul]; exact Nat.add_le_add_right (Nat.div_mul_le_self _ _) _
  refine (Fintype.card_le_of_injective (fun j => (⟨(e j.1 : ℕ) % m, Nat.mod_lt _ hm⟩ : Fin m)) ?_).trans
    (Fintype.card_fin m).le
  rintro ⟨j, hj⟩ ⟨k, hk⟩ h
  have h1 : (e j : ℕ) / m = (e k : ℕ) / m := by simpa using congrArg Fin.val (hj.trans hk.symm)
  have h2 : (e j : ℕ) % m = (e k : ℕ) % m := by simpa using congrArg Fin.val h
  exact Subtype.ext (e.injective (Fin.ext (by
    rw [← Nat.div_add_mod (e j : ℕ) m, ← Nat.div_add_mod (e k : ℕ) m, h1, h2])))

lemma finite_coordinate_encoding [Val] [Nonempty ι] {J K1 K2 : Type} [Fintype J] [Fintype K1] [Fintype K2] (blo_104 : card J ≤ s)
    (h1 : card K1 = b) (h2 : card K2 = b + 2) {a : (ι → F) → J → K1 → F} {o : (ι → F) → J → K2 → F}
    (G : (K1 → F) → K2 → F) (ha : ∀ j k, depends_on_one_coordinate (a · j k)) (ho : ∀ j k, depends_on_one_coordinate (o · j k)) :
    joint_weight_filtration (finite_family_size_bound_1 s b) fun x => algebraic_independent_of_adjoin_eq_top (∀ j, o x j = G (a x j)) := by
  obtain ⟨n, grp, hn, hg⟩ := coprime_log_growth_estimate J (m := 2 ^ b) (by positivity)
  have hi : ∀ i : Fin n, joint_weight_filtration (1000 * 2 ^ (b + 1) * (b + (b + 2) + 1) * (b + 1 + 1) ^ 2)
      fun x => algebraic_independent_of_adjoin_eq_top (∀ j : {j // grp j = i}, o x j = G (a x j)) := fun i => by
    have hσ : card {j // grp j = i} + 2 ^ card K1 ≤ 2 ^ (b + 1) := by
      rw [h1, pow_succ]; have := hg i; omega
    refine growth_le_of_power_bound (coordinate_dependence_card_bound hσ (a := fun x j => a x j) (o := fun x j => o x j) (g := fun _ => G)
      (fun j k => ha j k) (fun j k => ho j k)
      fun j k => ⟨Classical.arbitrary ι, fun _ => G j k, fun _ => rfl⟩) ?_
    rw [h1, h2]; gcongr; rw [pow_succ]; have := hg i; omega
  refine joint_weight_filtration.mono (joint_weight_filtration_forall hi) ?_ fun x => ?_
  · have e1 : n * 2 ^ (b + 1) ≤ 2 * (s + 2 ^ b) := by rw [pow_succ]; nlinarith
    have e2 : (b + (b + 2) + 1) * (b + 1 + 1) ^ 2 ≤ 12 * (b + 1) ^ 3 := by
      nlinarith [Nat.zero_le (b ^ 3), Nat.zero_le (b ^ 2), Nat.zero_le b]
    calc Fintype.card (Fin n) * (1000 * 2 ^ (b + 1) * (b + (b + 2) + 1) * (b + 1 + 1) ^ 2)
        = 1000 * (n * 2 ^ (b + 1)) * ((b + (b + 2) + 1) * (b + 1 + 1) ^ 2) := by
          rw [Fintype.card_fin]; ring
      _ ≤ 1000 * (2 * (s + 2 ^ b)) * (12 * (b + 1) ^ 3) := by gcongr
      _ = finite_family_size_bound_1 s b := by unfold finite_family_size_bound_1; ring
  · congr 1; exact propext ⟨fun h j => h _ ⟨j, rfl⟩, fun h i j => h j⟩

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
  · simp only [presentation_differential_height, encoded_label, extended_column, padic_presentation_condition.ev, Sum.elim_inr, Sum.elim_inl]
    rw [Function.leftInverse_invFun hn c.1, h.decode_encode_list]

lemma encoded_coordinate_depends_on_one [Nonempty ι] (nm : V.WeightedColumnData → N → F) (f : @padic_presentation_condition V) (arg : @ConjugateIntegralOrder V → ι) (k) :
    depends_on_one_coordinate fun x : ι → F => extended_column nm f (fun t => x (arg t)) k := by
  rcases f with s | c
  · exact ⟨Classical.arbitrary ι, fun _ => 0, fun _ => rfl⟩
  rcases k with n | k
  · exact ⟨Classical.arbitrary ι, fun _ => nm c.1 n, fun _ => rfl⟩
  · exact ⟨arg (.inr k), c.2.2 k, fun _ => rfl⟩

lemma decoder_mem_weight_filtration (h : W.SignExponentEncoding V dec enc) (f : @padic_presentation_condition V) (arg : @ConjugateIntegralOrder V → ι) (o : K → ι) :
    @joint_weight_filtration W ι 10 fun x => presentation_differential_height dec f (fun t => x (arg t)) fun k => x (o k) := by
  let _ : Val := W
  have : Nonempty ι := ⟨arg (.inl 0)⟩
  have hl : ∀ t, depends_on_one_coordinate fun x : ι → F => x (arg t) := fun t => ⟨arg t, id, fun _ => rfl⟩
  rcases f with s | c
  · refine growth_le_of_power_bound (joint_weight_filtration_congr (joint_weight_filtration.val (hl (.inl 0)) (hl (.inl 1)) (hl (.inl 2))
      (fun a b c => ((s ![a, b, c] : SignType) : DifferentialHeightData)) fun a b c => ⟨_, rfl⟩) fun x => ?_) (by norm_num)
    simp only [presentation_differential_height, Sum.elim_inl]
    congr 2; funext t; fin_cases t <;> rfl
  · exact finite_configuration_condition_holds_2 ι 1 _ _ ⟨arg (.inl 0), c.2.1, fun _ => rfl⟩
      (joint_weight_filtration.exists_integral_matrix_of_real_roots (h.is_unit_of_invertible_change c.1) (g := fun x k => x (o k)) fun k => ⟨o k, id, fun _ => rfl⟩)

lemma exists_bounded_coordinate_encoding [Fintype K] [Fintype N] [Nonempty V.WeightedColumnData] (h : W.SignExponentEncoding V dec enc) {nm : V.WeightedColumnData → N → F}
    (hn : nm.Injective) (h1 : card N + V.a = b) (h2 : card K = b + 2) {C : Type} [Fintype C] (hC : card C ≤ s)
    (arg : C → @ConjugateIntegralOrder V → ι) (rel : C → @padic_presentation_condition V) :
    @joint_weight_filtration W ι (s * (b + 12) + finite_family_size_bound_1 s b) fun x => ∏ c, @padic_presentation_condition.ev V (rel c) fun t => x (arg c t) := by
  let _ : Val := W
  rcases isEmpty_or_nonempty C with analytic_geometry | ⟨⟨c0⟩⟩
  · exact joint_weight_filtration_congr joint_weight_filtration_one fun x => by simp
  have : Nonempty ι := ⟨arg c0 (.inl 0)⟩
  have hL := finite_coordinate_encoding (ι := ι ⊕ C × K) (J := C) (K1 := N ⊕ Fin V.a) (K2 := K) hC
    (by rw [Fintype.card_sum, Fintype.card_fin, h1]) h2
    (a := fun y c k => extended_column nm (rel c) (fun t => y (.inl (arg c t))) k) (o := fun y c k => y (.inr (c, k)))
    (encoded_label nm enc) (fun c k => encoded_coordinate_depends_on_one nm (rel c) (fun t => Sum.inl (arg c t)) k)
    fun c k => ⟨.inr (c, k), id, fun _ => rfl⟩
  have hP := joint_weight_sum (B := C × K) (joint_weight_filtration.valuation_bound_finset_prod (J := Option C) (s := fun j => Option.elim j (finite_family_size_bound_1 s b) fun _ => 10)
    (Φ := fun j y => Option.elim j (algebraic_independent_of_adjoin_eq_top (∀ c, (fun k => y (.inr (c, k))) =
        encoded_label nm enc fun k => extended_column nm (rel c) (fun t => y (.inl (arg c t))) k))
      fun c => presentation_differential_height dec (rel c) (fun t => y (.inl (arg c t))) fun k => y (.inr (c, k)))
    fun j => by
      cases j with
      | none => exact hL
      | some c => exact decoder_mem_weight_filtration h (rel c) (fun t => Sum.inl (arg c t)) fun k => Sum.inr (c, k))
  refine joint_weight_filtration.mono hP ?_ fun x => ?_
  · simp only [Fintype.sum_option, Option.elim, Finset.sum_const, Finset.card_univ, smul_eq_mul,
      Fintype.card_prod, h2]
    nlinarith
  · let frame_residual : C × K → F := fun p => encoded_label nm enc (extended_column nm (rel p.1) fun t => x (arg p.1 t)) p.2
    simp only [Fintype.prod_option, Option.elim, Sum.elim_inl, Sum.elim_inr]
    calc _ = ∑ y : C × K → F, algebraic_independent_of_adjoin_eq_top (y = frame_residual) *
          ∏ c, presentation_differential_height dec (rel c) (fun t => x (arg c t)) fun k => y (c, k) := by
          refine Finset.sum_congr rfl fun y _ => ?_
          congr 1; apply indicator_congr; constructor
          · intro hy; funext ⟨c, k⟩; exact congrFun (hy c) k
          · rintro rfl c; rfl
      _ = _ := by rw [sum_indicator_eq_mul]; exact Finset.prod_congr rfl fun c _ => decode_encode_eq_eval h hn _ _

lemma valuation_exponents_transfer [Fintype K] [Fintype N] [Nonempty V.WeightedColumnData] (h : W.SignExponentEncoding V dec enc) {nm : V.WeightedColumnData → N → F}
    (hn : nm.Injective) (h1 : card N + V.a = b) (h2 : card K = b + 2) {Θ : (modular_matrix_space T → ι → F) → DifferentialHeightData}
    (H : @has_prescribed_valuation_exponents V _ _ s Θ) : @has_prescribed_valuation_exponents W _ _ (s * (b + 13) + finite_family_size_bound_1 s b) Θ := by
  let _ : Val := W
  obtain ⟨A, PeriodGrowthBounds, _, _, arg, rel, hA, h_le_1542, hΘ⟩ := H
  exact prescribed_exponents_mono_congr (prescribed_exponents_sum (B := A) (prescribed_exponents_of_prefix_permutation (exists_bounded_coordinate_encoding h hn h1 h2 h_le_1542 arg rel))) (by nlinarith) hΘ

lemma exists_reindex_disjoint_dependencies [Nonempty V.WeightedColumnData] (h : card V.WeightedColumnData * 2 ^ V.a ≤ 2 ^ b) :
    V.a ≤ b ∧ ∃ nm : V.WeightedColumnData → Fin (b - V.a) → F, nm.Injective := by
  have ha : V.a ≤ b := (Nat.pow_le_pow_iff_right (by norm_num)).mp
    ((Nat.le_mul_of_pos_left _ Fintype.card_pos).trans h)
  refine ⟨ha, ?_⟩
  have hc : card V.WeightedColumnData ≤ card (Fin (b - V.a) → F) := by
    rw [show 2 ^ b = 2 ^ (b - V.a) * 2 ^ V.a by rw [← pow_add, Nat.sub_add_cancel ha]] at h
    simpa [Fintype.card_fun] using Nat.le_of_mul_le_mul_right h (by positivity)
  obtain ⟨e⟩ := Function.Embedding.nonempty_of_card_le hc
  exact ⟨e, e.injective⟩

theorem differential_height_family_condition.finite_family_transfer [Fintype K] (h : W.SignExponentEncoding V dec enc) (h1 : card V.WeightedColumnData * 2 ^ V.a ≤ 2 ^ b)
    (h2 : card K = b + 2) {α : ℕ} {I : Type} {Φ : I → (modular_matrix_space T → ι → F) → DifferentialHeightData} (H : @differential_height_family_condition V _ _ _ s α Φ) :
    @differential_height_family_condition W _ _ _ (10 ^ 5 * (s + 2 ^ b) * (b + 1) ^ 3) α Φ := by
  let _ : Val := W
  obtain ⟨D, _, Θ, d, hD, H', hΦ⟩ := H
  refine ⟨D, ‹_›, Θ, d, hD, ?_, hΦ⟩
  rcases isEmpty_or_nonempty V.WeightedColumnData with hT | hT
  · refine prescribed_exponents_mono_congr (has_prescribed_valuation_exponents.lift' (V := V) (V' := W) (fun t => isEmptyElim t) H') ?_ fun _ => rfl
    have : s ≤ (s + 2 ^ b) * (b + 1) ^ 3 := (Nat.le_add_right s _).trans (Nat.le_mul_of_pos_right _ (by positivity))
    rw [mul_assoc]; exact this.trans (Nat.le_mul_of_pos_left _ (by norm_num))
  obtain ⟨ha, nm, hn⟩ := exists_reindex_disjoint_dependencies h1
  refine prescribed_exponents_mono_congr (valuation_exponents_transfer h hn (by rw [Fintype.card_fin, Nat.sub_add_cancel ha]) h2 H') ?_ fun _ => rfl
  have e1 : b + 1 ≤ (b + 1) ^ 3 := Nat.le_self_pow (by norm_num) _
  have e2 : s * (b + 13) ≤ (s + 2 ^ b) * (13 * (b + 1) ^ 3) := Nat.mul_le_mul (by omega) (by omega)
  calc s * (b + 13) + finite_family_size_bound_1 s b ≤ (s + 2 ^ b) * (13 * (b + 1) ^ 3) + finite_family_size_bound_1 s b := by gcongr
    _ = 24013 * ((s + 2 ^ b) * (b + 1) ^ 3) := by unfold finite_family_size_bound_1; ring
    _ ≤ 10 ^ 5 * ((s + 2 ^ b) * (b + 1) ^ 3) := by gcongr; norm_num
    _ = _ := by ring
end

def signed_integer_vector (b D : ℕ) (p : SignType × ℤ) : Fin (b + 2) → F :=
  Fin.cons (if p.1 = 0 then 0 else 1) (Fin.cons (if p.1 = 1 then 0 else 1) (valuation_nat_cast_eq_one_of_ne_zero b (p.2 + D).toNat))

lemma shifted_coordinate_norm_identity {D : ℕ} (hD : 2 * D < 2 ^ b) {p : SignType × ℤ} (hp : |p.2| ≤ D) :
    ((if signed_integer_vector b D p 0 = 0 then 0 else if signed_integer_vector b D p 1 = 0 then 1 else -1 : SignType),
      (integral_field_realization_norm_of_coords (fun k : Fin b => signed_integer_vector b D p k.succ.succ) : ℤ) - D) = p := by
  obtain ⟨σ, h⟩ := p
  have hk : (fun k : Fin b => signed_integer_vector b D (σ, h) k.succ.succ) = valuation_nat_cast_eq_one_of_ne_zero b (h + D).toNat := by
    funext k; simp [signed_integer_vector]
  have h1 := abs_le.mp hp
  have hlt : (h + D).toNat < 2 ^ b := by omega
  rw [hk, decode_encode_of_lt_two_pow hlt]
  refine Prod.ext ?_ ?_
  · cases σ <;> simp [signed_integer_vector]
  · simp only; omega

end
end Ari_102.PolynomialEliminationData
