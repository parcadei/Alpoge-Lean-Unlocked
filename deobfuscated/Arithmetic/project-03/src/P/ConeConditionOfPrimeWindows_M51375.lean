module
public import P.Core_M77255
public import P.EffectiveFormBoundMono_M06258

@[expose] public section

noncomputable section
namespace Corollaries_1.DifferentialMatrixModel
open MvPolynomial w_arith.V.EffectiveForm_1

private theorem nonexceptional_comp_injective {α β F : Type} [CommRing F] {e : ℕ} {f : α → β} (hf : Function.Injective f)
    {t : β → F} (h : ¬ Exceptional_1 e t) : ¬ Exceptional_1 e (t ∘ f) := by
  rintro ⟨H, hH, hb, hz⟩
  refine h ⟨rename f H, fun h0 => hH (rename_injective f hf (by rw [h0, map_zero])),
    bombieri_lang_height_conjecture_1.bounded_rename_of_le hb f, ?_⟩
  rw [aeval_rename]
  exact hz

private theorem mv_polynomial_total_degree_map_le {γ R S : Type} [CommSemiring R] [CommSemiring S] (f : R →+* S)
    (P : MvPolynomial γ R) : (map f P).totalDegree ≤ P.totalDegree :=
  Finset.sup_mono (support_map_subset f P)

private def specialize_left_variables_1 {α σ F : Type} [Field F] (y : α → F) (H : MvPolynomial (α ⊕ σ) ℤ) : MvPolynomial σ F :=
  map (aeval y).toRingHom (sumAlgEquiv ℤ σ α (rename Sum.swap H))

private theorem eval_partial_specialization_2 {α σ F : Type} [Field F] (y : α → F) (x : σ → F) (H : MvPolynomial (α ⊕ σ) ℤ) :
    eval x (specialize_left_variables_1 y H) = aeval (Sum.elim y x) H := by
  induction H using MvPolynomial.induction_on with
  | C a => simp [specialize_left_variables_1]
  | add p q hp hq => simp only [specialize_left_variables_1, map_add] at hp hq ⊢; rw [hp, hq]
  | mul_X p i hp =>
    simp only [specialize_left_variables_1, map_mul] at hp ⊢
    rw [hp]
    rcases i with a | s <;> simp

private theorem partial_specialization_ne_zero {α σ F : Type} [Field F] {e : ℕ} {y : α → F} (hy : ¬ Exceptional_1 e y)
    {H : MvPolynomial (α ⊕ σ) ℤ} (hH : H ≠ 0) (hb : Bounded_1 e H) : specialize_left_variables_1 y H ≠ 0 := by
  intro h0
  have hG : sumAlgEquiv ℤ σ α (rename Sum.swap H) ≠ 0 := by
    intro h
    apply hH
    apply rename_injective _ Sum.swap_leftInverse.injective
    apply (sumAlgEquiv ℤ σ α).injective
    rw [h, map_zero, map_zero]
  obtain ⟨n, hn⟩ := ne_zero_iff.1 hG
  refine hy ⟨_, hn, bombieri_lang_height_conjecture_1.bounded_sum_equiv_coeff_2 (bombieri_lang_height_conjecture_1.bounded_rename_of_le hb _) n, ?_⟩
  have := congrArg (fun P : MvPolynomial σ F => P.coeff n) h0
  rw [specialize_left_variables_1, coeff_map] at this
  simpa using this

private theorem total_degree_partial_specialization_le {α σ F : Type} [Fintype α] [Fintype σ] [Field F] (y : α → F)
    (H : MvPolynomial (α ⊕ σ) ℤ) : (specialize_left_variables_1 y H).totalDegree ≤ H.totalDegree := by
  refine (mv_polynomial_total_degree_map_le _ _).trans ?_
  refine Finset.sup_le fun n hn => ?_
  obtain ⟨b, hb⟩ := ne_zero_iff.1 (mem_support_iff.1 hn)
  rw [bombieri_lang_height_conjecture_1.coeff_coeff_sum_alg_equiv] at hb
  have hle := le_totalDegree (mem_support_iff.2 hb)
  have h_loc_25116 := totalDegree_rename_le Sum.swap H
  rw [Finsupp.sum_fintype _ _ (fun _ => rfl), Fintype.sum_sum_type] at hle
  rw [Finsupp.sum_fintype _ _ (fun _ => rfl)]
  simp only [Finsupp.sumElim_apply, Sum.elim_inl, Sum.elim_inr] at hle
  omega

private def polynomial_of_bounded_coefficients {V : Type} [Fintype V] [DecidableEq V] (e : ℕ)
    (c : (V → Fin (e + 1)) → Finset.Icc (-(2 ^ e : ℤ)) (2 ^ e)) : MvPolynomial V ℤ :=
  ∑ a, monomial (Finsupp.equivFunOnFinite.symm fun v => (a v : ℕ)) (c a : ℤ)

private theorem exists_bounded_coefficients {V : Type} [Fintype V] [DecidableEq V] {e : ℕ} {H : MvPolynomial V ℤ}
    (hb : Bounded_1 e H) : ∃ c, polynomial_of_bounded_coefficients e c = H := by
  have hc : ∀ m, H.coeff m ∈ Finset.Icc (-(2 ^ e : ℤ)) (2 ^ e) := by
    intro m
    by_cases hm : m ∈ H.support
    · have h1 : (H.coeff m).natAbs ≤ 2 ^ e :=
        (Finset.single_le_sum (f := fun a => (H.coeff a).natAbs) (fun _ _ => Nat.zero_le _) hm).trans hb.2
      have h2 : |H.coeff m| ≤ 2 ^ e := by
        rw [Int.abs_eq_natAbs]
        exact_mod_cast h1
      exact Finset.mem_Icc.2 (abs_le.1 h2)
    · rw [notMem_support_iff.1 hm]
      exact Finset.mem_Icc.2 ⟨by simp, by positivity⟩
  refine ⟨fun a => ⟨H.coeff (Finsupp.equivFunOnFinite.symm fun v => (a v : ℕ)), hc _⟩, ?_⟩
  ext m
  simp only [polynomial_of_bounded_coefficients, coeff_sum, coeff_monomial]
  by_cases hm : H.coeff m = 0
  · rw [hm]
    refine Finset.sum_eq_zero fun a _ => ?_
    split_ifs with h
    · rw [h, hm]
    · rfl
  · have exists_weighted_homogeneous_monic_relation : ∀ v, m v < e + 1 := by
      intro v
      have h1 := le_totalDegree (mem_support_iff.2 hm)
      rw [Finsupp.sum_fintype _ _ (fun _ => rfl)] at h1
      have h2 := Finset.single_le_sum (f := fun i => m i) (fun _ _ => Nat.zero_le _) (Finset.mem_univ v)
      have := hb.1
      omega
    rw [Finset.sum_eq_single (fun v => ⟨m v, exists_weighted_homogeneous_monic_relation v⟩)]
    · have hm' : (Finsupp.equivFunOnFinite.symm fun v => ((⟨m v, exists_weighted_homogeneous_monic_relation v⟩ : Fin (e + 1)) : ℕ)) = m := by
        ext v
        simp
      simp only [hm', ite_true]
    · intro a _ ha
      split_ifs with h
      · refine absurd ?_ ha
        funext v
        apply Fin.ext
        simpa using DFunLike.congr_fun h v
      · rfl
    · intro h
      exact absurd (Finset.mem_univ _) h

private theorem card_coefficient_box (V : Type) [Fintype V] [DecidableEq V] (e : ℕ) :
    Fintype.card ((V → Fin (e + 1)) → Finset.Icc (-(2 ^ e : ℤ)) (2 ^ e)) =
      (2 ^ (e + 1) + 1) ^ (e + 1) ^ Fintype.card V := by
  rw [Fintype.card_fun, Fintype.card_fun, Fintype.card_fin, Fintype.card_coe, Int.card_Icc]
  congr 1
  have : (2 ^ e + 1 - -(2 ^ e) : ℤ) = ((2 ^ (e + 1) + 1 : ℕ) : ℤ) := by push_cast; ring
  rw [this, Int.toNat_natCast]

private theorem point_set_condition_mono {σ ν F : Type} [Fintype σ] [Field F] {M N : ℕ} (h : M ≤ N)
    {T : Set ((σ ⊕ ν → F) × (σ → σ ⊕ ν → F))} (hT : point_set_condition N T) : point_set_condition M T :=
  fun H hH hd => hT H hH (hd.trans h)

private theorem cone_condition_of_prime_windows {α σ ν F : Type} [Fintype α] [Fintype σ] [Field F] {e : ℕ} {y : α → F}
    (hy : ¬ Exceptional_1 e y) {T : Set ((σ ⊕ ν → F) × (σ → σ ⊕ ν → F))}
    (hT : point_set_condition (e * (2 ^ (e + 1) + 1) ^ (e + 1) ^ (Fintype.card α + Fintype.card σ)) T) :
    ∃ p ∈ T, ¬ Exceptional_1 e (Sum.elim y fun s => p.1 (.inl s)) := by
  classical
  let Q : MvPolynomial σ F := ∏ c : (α ⊕ σ → Fin (e + 1)) → Finset.Icc (-(2 ^ e : ℤ)) (2 ^ e),
    if polynomial_of_bounded_coefficients e c ≠ 0 ∧ Bounded_1 e (polynomial_of_bounded_coefficients e c) then specialize_left_variables_1 y (polynomial_of_bounded_coefficients e c) else 1
  have hQ : Q ≠ 0 := Finset.prod_ne_zero_iff.2 fun c _ => by
    split_ifs with h
    exacts [partial_specialization_ne_zero hy h.1 h.2, one_ne_zero]
  have exists_weighted_homogeneous_monic_relation : Q.totalDegree ≤ e * (2 ^ (e + 1) + 1) ^ (e + 1) ^ (Fintype.card α + Fintype.card σ) := by
    refine (totalDegree_finsetProd _ _).trans ((Finset.sum_le_card_nsmul _ _ e fun c _ => ?_).trans ?_)
    · split_ifs with h
      exacts [(total_degree_partial_specialization_le y _).trans h.2.1, by simp]
    · rw [Finset.card_univ, card_coefficient_box, smul_eq_mul, mul_comm, Fintype.card_sum]
  obtain ⟨p, hp, eva_108⟩ := hT Q hQ exists_weighted_homogeneous_monic_relation
  refine ⟨p, hp, ?_⟩
  rintro ⟨H, hH, hb, hz⟩
  obtain ⟨c, rfl⟩ := exists_bounded_coefficients hb
  apply eva_108
  rw [map_prod]
  refine Finset.prod_eq_zero (Finset.mem_univ c) ?_
  simp only [ne_eq, hH, not_false_eq_true, hb, and_self, ite_true, eval_partial_specialization_2]
  exact hz

private def split_last_variable (U σ : Type) (r : ℕ) : U ⊕ Fin (r + 1) × σ → (U ⊕ Fin r × σ) ⊕ σ
  | .inl u => .inl (.inl u)
  | .inr (i, s) => Fin.lastCases (.inr s) (fun j => .inl (.inr (j, s))) i

private theorem variable_index_injective (U σ : Type) (r : ℕ) : Function.Injective (split_last_variable U σ r) := by
  intro a b h
  rcases a with u | ⟨i, s⟩ <;> rcases b with u' | ⟨i', s'⟩
  · simpa [split_last_variable] using h
  · induction i' using Fin.lastCases <;> simp [split_last_variable] at h
  · induction i using Fin.lastCases <;> simp [split_last_variable] at h
  · induction i using Fin.lastCases <;> induction i' using Fin.lastCases <;> simp_all [split_last_variable]

theorem finite_type_field_condition_1 : point_set_condition_of_not_exceptional := by
  intro e r U σ ν F _ _ _ z T hz hT
  induction r with
  | zero =>
    refine ⟨Fin.elim0, fun i => i.elim0, ?_⟩
    have := nonexceptional_comp_injective (f := Sum.elim id fun q : Fin 0 × σ => q.1.elim0) (fun a b _ => by
      rcases a with u | ⟨i, _⟩
      · rcases b with u' | ⟨i', _⟩
        · simpa using ‹_›
        · exact i'.elim0
      · exact i.elim0) hz
    refine cast (congrArg (fun t => ¬ Exceptional_1 e t) ?_) this
    funext x
    rcases x with u | ⟨i, _⟩
    · rfl
    · exact i.elim0
  | succ r ih =>
    have hle : e * (2 ^ (e + 1) + 1) ^ (e + 1) ^ (Fintype.card U + r * Fintype.card σ) ≤
        e * (2 ^ (e + 1) + 1) ^ (e + 1) ^ (Fintype.card U + (r + 1) * Fintype.card σ) := by
      gcongr
      all_goals omega
    obtain ⟨p, hp, hex⟩ := ih (point_set_condition_mono hle hT)
    obtain ⟨q, hq, h_arg_13530⟩ := cone_condition_of_prime_windows hex (T := T) (by
      convert hT using 4
      simp only [Fintype.card_sum, Fintype.card_prod, Fintype.card_fin]
      ring)
    refine ⟨Fin.snoc (α := fun _ => (σ ⊕ ν → F) × (σ → σ ⊕ ν → F)) p q, fun i => ?_, ?_⟩
    · induction i using Fin.lastCases <;> simp [hp, hq]
    · have := nonexceptional_comp_injective (variable_index_injective U σ r) h_arg_13530
      refine cast (congrArg (fun t => ¬ Exceptional_1 e t) ?_) this
      funext x
      rcases x with u | ⟨i, s⟩
      · rfl
      · induction i using Fin.lastCases <;> simp [split_last_variable]

end Corollaries_1.DifferentialMatrixModel
