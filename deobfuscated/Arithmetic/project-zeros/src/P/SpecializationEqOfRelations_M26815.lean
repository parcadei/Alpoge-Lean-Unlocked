module

public import P.PairingIncrementsNonneg_M34854

@[expose] public section

noncomputable section
open scoped BigOperators

namespace ExtendedRiemannHypothesis_1.Local_1.ResidueConfigurations_1.CommonMeasureFamily

open Ari_102 Ari_102.PrimeLocalAnalysis com_125.Field ExtendedRiemannHypothesis_1.Local_1.ResidueConfigurations_1

variable {S : rational_scale_bound} {D : Type} [Fintype D] [DecidableEq D] (L : invariant_pair_family S D)

theorem filtered_sign_congr_mod (P j : ℕ) (a T T' : ℤ) (h : T % P = T' % P) : filtered_sign_index P j a T = filtered_sign_index P j a T' := by
  have h' : T ≡ T' [ZMOD P] := h
  unfold filtered_sign_index
  split_ifs
  · rw [(h'.add_right (a % P)).eq]
  · rw [(h'.sub_left (a % P)).eq]

theorem level_succ_recurrence (j : ℕ) (ω : characteristic_locus) (c : D) :
    (S.P : ℤ) * L.T (j + 1) ω c = L.T j ω c - filtered_sign_index S.P j (L.level_integer_value j ω c) (L.T j ω c) := by
  have hd : (S.P : ℤ) ∣ L.T j ω c - filtered_sign_index S.P j (L.level_integer_value j ω c) (L.T j ω c) := by
    refine Int.dvd_of_emod_eq_zero ?_
    rw [Int.sub_emod, GeneratedSubspace.filtered_sign_index_mod, sub_self, Int.zero_emod]
  simp only [invariant_pair_family.T]
  exact Int.mul_ediv_cancel' hd

theorem level_diff_eq_pow_mul (ω ω' : characteristic_locus) (c : D) (i : ℕ)
    (h : ∀ l < i, filtered_sign_index S.P l (L.level_integer_value l ω c) (L.T l ω c) = filtered_sign_index S.P l (L.level_integer_value l ω' c) (L.T l ω' c)) :
    L.T 0 ω c - L.T 0 ω' c = (S.P : ℤ) ^ i * (L.T i ω c - L.T i ω' c) := by
  induction i with
  | zero => simp
  | succ i ih =>
    have e1 := level_succ_recurrence L i ω c
    have e2 := level_succ_recurrence L i ω' c
    rw [h i (by omega)] at e1
    rw [ih (fun l hl => h l (by omega))]
    linear_combination (-(S.P : ℤ) ^ i) * e1 + (S.P : ℤ) ^ i * e2

theorem specialization_eq_of_relations (k : ℕ) (ω ω' : characteristic_locus) (c : D) :
    L.exists_residue_specialization k ω c = L.exists_residue_specialization k ω' c ↔ (S.P : ℤ) ^ k ∣ L.T 0 ω' c - L.T 0 ω c := by
  have e : ∀ h_loc_8995 : characteristic_locus, L.exists_residue_specialization k h_loc_8995 c = ((L.T 0 h_loc_8995 c : ℤ) : ZMod (S.P ^ k)) := fun h_loc_8995 => by
    simp [invariant_pair_family.exists_residue_specialization, change_residue_modulus, invariant_pair_family.T]
  rw [e, e, ZMod.intCast_eq_intCast_iff_dvd_sub, Nat.cast_pow]

theorem digit_eq_iff_mod_eq (l : ℕ) (ω ω' : characteristic_locus) (c : D) (ha : L.level_integer_value l ω c = L.level_integer_value l ω' c) :
    L.δ l ω c = L.δ l ω' c ↔ L.T l ω c % S.P = L.T l ω' c % S.P := by
  have hs : root_weight_of_positive_form l * root_weight_of_positive_form l = 1 := by
    unfold root_weight_of_positive_form
    rw [← mul_pow]
    norm_num
  simp only [invariant_pair_family.δ, ha]
  rw [ZMod.intCast_eq_intCast_iff']
  constructor
  · intro h
    have h1 := (Int.ModEq.add_left_cancel' (L.level_integer_value l ω' c) h).mul_left (root_weight_of_positive_form l)
    rw [← mul_assoc, ← mul_assoc, hs, one_mul, one_mul] at h1
    exact h1
  · intro h
    exact ((show L.T l ω c ≡ L.T l ω' c [ZMOD S.P] from h).mul_left (root_weight_of_positive_form l)).add_left (L.level_integer_value l ω' c)

theorem residue_triple_to_digits (j : ℕ) (hj : j < S.r) :
    observable_relation (fun ω => (L.exists_residue_specialization (j + 1) ω, L.V ω, L.A ω))
      (fun ω => ((fun i : Fin (j + 1) => L.δ i ω), L.V ω, L.A ω)) := by
  intro ω ω' h
  simp only [Prod.mk.injEq] at h ⊢
  obtain ⟨hδ, hV, hA⟩ := h
  refine ⟨?_, hV, hA⟩
  funext c
  have ha : ∀ l, L.level_integer_value l ω c = L.level_integer_value l ω' c := fun l => by simp only [invariant_pair_family.level_integer_value, hV, hA]
  have hT : ∀ l ≤ j, L.T l ω c % S.P = L.T l ω' c % S.P := fun l hl =>
    (digit_eq_iff_mod_eq L l ω ω' c (ha l)).1 (congrFun (congrFun hδ ⟨l, by omega⟩) c)
  have h_loc_10909 : ∀ l < j + 1,
      filtered_sign_index S.P l (L.level_integer_value l ω' c) (L.T l ω' c) = filtered_sign_index S.P l (L.level_integer_value l ω c) (L.T l ω c) := by
    intro l hl
    rw [ha l]
    exact filtered_sign_congr_mod _ _ _ _ _ (hT l (by omega)).symm
  rw [specialization_eq_of_relations L, level_diff_eq_pow_mul L ω' ω c (j + 1) h_loc_10909]
  exact dvd_mul_right _ _

theorem digits_to_residue_triple (j : ℕ) (hj : j < S.r) :
    observable_relation (fun ω => ((fun i : Fin (j + 1) => L.δ i ω), L.V ω, L.A ω))
      (fun ω => (L.exists_residue_specialization (j + 1) ω, L.V ω, L.A ω)) := by
  intro ω ω' h
  simp only [Prod.mk.injEq] at h ⊢
  obtain ⟨hres, hV, hA⟩ := h
  refine ⟨?_, hV, hA⟩
  funext i c
  have ha : ∀ l, L.level_integer_value l ω c = L.level_integer_value l ω' c := fun l => by simp only [invariant_pair_family.level_integer_value, hV, hA]
  have hdvd : (S.P : ℤ) ^ (j + 1) ∣ L.T 0 ω' c - L.T 0 ω c :=
    (specialization_eq_of_relations L (j + 1) ω ω' c).1 (congrFun hres c)
  have hP : (S.P : ℤ) ≠ 0 := by exact_mod_cast NeZero.ne S.P
  have key : ∀ m ≤ j + 1, ∀ l < m, L.T l ω c % S.P = L.T l ω' c % S.P := by
    intro m
    induction m with
    | zero => intro _ l hl; omega
    | succ m ih =>
      intro hm l hl
      have ih' := ih (by omega)
      by_cases hlm : l < m
      · exact ih' l hlm
      · have hl' : l = m := by omega
        rw [hl']
        have h_loc_10909 : ∀ l' < m,
            filtered_sign_index S.P l' (L.level_integer_value l' ω' c) (L.T l' ω' c) = filtered_sign_index S.P l' (L.level_integer_value l' ω c) (L.T l' ω c) := by
          intro l' h_loc_822
          rw [ha l']
          exact filtered_sign_congr_mod _ _ _ _ _ (ih' l' h_loc_822).symm
        rw [level_diff_eq_pow_mul L ω' ω c m h_loc_10909] at hdvd
        have h1 : (S.P : ℤ) ^ m * S.P ∣ (S.P : ℤ) ^ m * (L.T m ω' c - L.T m ω c) := by
          rw [← pow_succ]
          exact (pow_dvd_pow _ hm).trans hdvd
        have h2 := (mul_dvd_mul_iff_left (pow_ne_zero m hP)).1 h1
        exact Int.modEq_iff_dvd.2 h2
  exact (digit_eq_iff_mod_eq L i ω ω' c (ha i)).2 (key (j + 1) le_rfl i i.isLt)

end ExtendedRiemannHypothesis_1.Local_1.ResidueConfigurations_1.CommonMeasureFamily
