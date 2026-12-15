module
public import P.ExistsBoundAfterMatrixMap_M55962
public import P.SquareCornerBounds_M24769

@[expose] public section

open Filter Topology
open scoped ENNReal
noncomputable section
namespace Ari_102.weighted_tuple_condition
open int_102 int_102.Sub
universe u
variable {R : Type} [CommRing R] {M : RelativeSubmoduleMeasure.{u} R} {ι κ : Type} [Fintype ι] [Fintype κ]

theorem iinf_eq_of_antitone_tail_eq {f g : ℕ → ℝ≥0∞} (hf : Antitone f) (hg : Antitone g) (q : ℕ)
    (h : ∀ n, q ≤ n → f n = g n) : ⨅ n, f n = ⨅ n, g n := by
  rw [← hf.iInf_nat_add q, ← hg.iInf_nat_add q]
  exact iInf_congr fun n => h _ (Nat.le_add_left q n)

variable (M) in
def sum_nat_abs_coeff_le (A B : ℕ → M.toint_102.Sub ι) : ℝ≥0∞ := ⨆ q, ⨅ q', M.rel (A q') (B q)

variable {A B C : ℕ → M.toint_102.Sub ι}

theorem sum_nat_abs_coeff_eq_zero (h : ∀ q, ∃ q', A q' ≤ B q) : sum_nat_abs_coeff_le M A B = 0 :=
  nonpos_iff_eq_zero.1 (iSup_le fun q => let ⟨q', hq⟩ := h q; (iInf_le _ q').trans (M.ree_100 hq).le)

theorem coeff_bound_independent_of_basis {A' B' : ℕ → M.toint_102.Sub κ} (hA : Antitone A) (hA' : Antitone A')
    (h : ∀ q q', q ≤ q' → M.rel (A q') (B q) = M.rel (A' q') (B' q)) : sum_nat_abs_coeff_le M A B = sum_nat_abs_coeff_le M A' B' :=
  iSup_congr fun q => iinf_eq_of_antitone_tail_eq (fun _ _ h => M.rel_monotone_left (hA h) _)
    (fun _ _ h => M.rel_monotone_left (hA' h) _) q (h q)

theorem coefficient_distance_triangle (A B C : ℕ → M.toint_102.Sub ι) : sum_nat_abs_coeff_le M A C ≤ sum_nat_abs_coeff_le M A B + sum_nat_abs_coeff_le M B C := by
  refine iSup_le fun q => ?_
  calc ⨅ n, M.rel (A n) (C q) ≤ ⨅ q', (sum_nat_abs_coeff_le M A B + M.rel (B q') (C q)) := le_iInf fun q' =>
        (iInf_mono fun n => M.rel_triangle_1 _ (B q') _).trans <| ENNReal.iInf_add.ge.trans <|
          add_le_add (le_iSup (fun q => ⨅ n, M.rel (A n) (B q)) q') le_rfl
    _ = sum_nat_abs_coeff_le M A B + ⨅ q', M.rel (B q') (C q) := ENNReal.add_iInf.symm
    _ ≤ _ := by gcongr; exact le_iSup (fun q => ⨅ q', M.rel (B q') (C q)) q

theorem antitone_sum_additivity (hA : Antitone A) (hB : Antitone B) (hC : Antitone C) (hCB : ∀ q, C q ≤ B q)
    (hBA : ∀ q, B q ≤ A q) : sum_nat_abs_coeff_le M A C = sum_nat_abs_coeff_le M A B + sum_nat_abs_coeff_le M B C := by
  refine le_antisymm (coefficient_distance_triangle A B C) ?_
  unfold sum_nat_abs_coeff_le
  refine (ENNReal.iSup_add_iSup_of_monotone
    (fun _ _ h => iInf_mono fun n => M.rel_antitone_right_1 (A n) (hB h))
    (fun _ _ h => iInf_mono fun n => M.rel_antitone_right_1 (B n) (hC h))).trans_le
    (iSup_mono fun q => le_iInf fun q' => ?_)
  have split : M.rel (A (max q q')) (C q) =
      M.rel (A (max q q')) (B q) + M.rel (A (max q q') ⊓ B q) (C q) := by
    rw [← M.rel_inf_right _ (C q), M.rel_add (inf_le_inf_left _ (hCB q)) inf_le_left, M.rel_inf_right]
    congr 1
    exact M.rel_eq_of_inf_eq (by
      rw [inf_eq_right.2 (inf_le_inf_left _ (hCB q)), inf_assoc, inf_eq_right.2 (hCB q)])
  refine le_trans ?_ (M.rel_monotone_left (hA (le_max_right q q')) _)
  rw [split]
  exact add_le_add (iInf_le _ _)
    ((iInf_le _ _).trans (M.rel_monotone_left (le_inf (hBA _) (hB (le_max_left q q'))) _))

variable {P : ℕ → M.toint_102.Sub Unit} (hP : Antitone P)

theorem transported_relation_axioms : SubobjectDistanceAxioms (exists_bounded_rational_witness hP) fun S T => sum_nat_abs_coeff_le M (tow hP S) (tow hP T) where
  ree_100 h := sum_nat_abs_coeff_eq_zero fun q => ⟨q, tow_mono hP h q⟩
  rel_inf_right S T := by
    have hS := (tower_matrix_structure hP S).anti
    rw [funext (tower_inf hP S T)]
    exact coeff_bound_independent_of_basis hS hS fun q q' h => M.rel_eq_of_inf_eq (by rw [← inf_assoc, inf_eq_left.2 (hS h)])
  rel_add hCB hBA := antitone_sum_additivity (tower_matrix_structure hP _).anti (tower_matrix_structure hP _).anti (tower_matrix_structure hP _).anti
    (tow_mono hP hCB) (tow_mono hP hBA)
  rel_map t S T := by
    have hS := (tower_matrix_structure hP S).anti
    have hT := (tower_matrix_structure hP T).anti
    rw [funext (tower_map_sup hP t S T), funext (tower_matrix_preimage hP t T)]
    refine (coeff_bound_independent_of_basis hS (fun _ _ h => sup_le_sup (int_102.Sub.map_monomial_1 t (hS h)) (hT h))
      fun q q' h => ?_).symm
    rw [← M.rel_map, M.rel_sup_right_1, ← M.rel_sup_left_of_le (hT h), sup_comm]

variable (M P) in
structure SubmoduleLimitModel where
  N : CompleteStrictRank.{u} R
  lim : ∀ {ι : Type} [Fintype ι], (ℕ → M.toint_102.Sub ι) → N.toint_102.Sub ι
  rel : ∀ {ι} [Fintype ι] {A B : ℕ → M.toint_102.Sub ι}, Antitone A → Antitone B →
    N.rel (lim A) (lim B) = sum_nat_abs_coeff_le M A fun q => B q ⊔ (P q).pow ι
  bot : ∀ ι [Fintype ι], lim (fun _ => (⊥ : M.toint_102.Sub ι)) = ⊥
  sup : ∀ {ι} [Fintype ι] {A B : ℕ → M.toint_102.Sub ι}, Antitone A → Antitone B →
    lim (fun q => A q ⊔ B q) = lim A ⊔ lim B
  map : ∀ {ι κ} [Fintype ι] [Fintype κ] (t : Matrix κ ι R) {A : ℕ → M.toint_102.Sub ι}, Antitone A →
    lim (fun q => (A q).map t) = (lim A).map t
  inf : ∀ {ι} [Fintype ι] {A B : ℕ → M.toint_102.Sub ι}, PowerDominatingFiltration P A → PowerDominatingFiltration P B →
    lim (fun q => A q ⊓ B q) = lim A ⊓ lim B
  comap : ∀ {ι κ} [Fintype ι] [Fintype κ] (t : Matrix κ ι R) {B : ℕ → M.toint_102.Sub κ}, PowerDominatingFiltration P B →
    lim (fun q => (B q).exi_108 t) = (lim B).exi_108 t

open Classical in
def mk' (A : ℕ → M.toint_102.Sub ι) : (exists_bounded_rational_witness hP).Sub ι := if h : Antitone A then mk hP A h else ⊥

theorem coe_localization_mk_eq_aeval_div (hA : Antitone A) : (mk' hP A).1 = shift_sample P A := by
  simp only [mk', hA, dite_true]
  rfl

omit [Fintype κ] in
private theorem mk_eq_of_shift_sample {S : (exists_bounded_rational_witness hP).Sub ι} (hA : Antitone A) (h : shift_sample P A = S.1) : mk' hP A = S :=
  Subtype.ext ((coe_localization_mk_eq_aeval_div hP hA).trans h)

include hP in
theorem differential_cover_transform : Nonempty (SubmoduleLimitModel M P) := by
  obtain ⟨N, φ, hφ⟩ := (RelativeSubmoduleMeasure.reindex_bounded_family (exists_bounded_rational_witness hP) _ (transported_relation_axioms hP)).exists_spanning_matrix_decomposition
  refine ⟨⟨N, fun A => φ.app _ (mk' hP A), ?_, ?_, ?_, ?_, ?_, ?_⟩⟩
  · intro ι _ A B hA hB
    rw [hφ]
    show sum_nat_abs_coeff_le M (tow hP (mk' hP A)) (tow hP (mk' hP B)) = _
    rw [funext (tower_of_shift_sample hP (coe_localization_mk_eq_aeval_div hP hA).symm), funext (tower_of_shift_sample hP (coe_localization_mk_eq_aeval_div hP hB).symm)]
    refine coeff_bound_independent_of_basis (power_dominating_sup hP hA).anti hA fun q q' h => ?_
    rw [sup_comm (A q'), M.rel_sup_left_of_le ((int_102.Sub.span_insert_one_pow_mono (hP h)).trans le_sup_right)]
  · intro ι _
    rw [mk_eq_of_shift_sample (S := ⊥) hP antitone_const (shift_sample_bot P), BotHomClass.map_bot]
  · intro ι _ A B hA hB
    rw [mk_eq_of_shift_sample (S := mk' hP A ⊔ mk' hP B) hP (show Antitone fun q => A q ⊔ B q from hA.sup hB)
      (by rw [shift_sample_sup, ← coe_localization_mk_eq_aeval_div hP hA, ← coe_localization_mk_eq_aeval_div hP hB]; rfl), SupHomClass.map_sup]
  · intro ι κ _ _ t A hA
    rw [mk_eq_of_shift_sample (S := (mk' hP A).map t) hP (fun _ _ h => int_102.Sub.map_monomial_1 t (hA h))
      (by rw [shift_sample_map, ← coe_localization_mk_eq_aeval_div hP hA]; rfl), φ.map_polynomial_action]
  · intro ι _ A B hA hB
    rw [mk_eq_of_shift_sample (S := mk' hP A ⊓ mk' hP B) hP (hA.log_quadratic_bound hB).anti
      (by rw [shift_sample_inf hA hB, ← coe_localization_mk_eq_aeval_div hP hA.anti, ← coe_localization_mk_eq_aeval_div hP hB.anti]; rfl), InfHomClass.map_inf]
  · intro ι κ _ _ t B hB
    rw [mk_eq_of_shift_sample (S := (mk' hP B).exi_108 t) hP (hB.exi_108 t).anti
      (by rw [shift_sample_comap t hB, ← coe_localization_mk_eq_aeval_div hP hB.anti]; rfl), φ.matrix_identity_2]

namespace SubmoduleLimitModel
variable (r : SubmoduleLimitModel M P)

theorem limit_le_add_card_mul (hA : Antitone A) (hB : Antitone B)
    (h : ∀ q, Tendsto (fun q' => M.rel (A q') (B q ⊔ (P q).pow ι)) atTop (𝓝 0)) : r.lim A ≤ r.lim B :=
  r.N.strict <| (r.rel hA hB).trans <|
    nonpos_iff_eq_zero.1 (iSup_le fun q => ge_of_tendsto' (h q) fun q' => iInf_le _ q')

theorem tendsto_rel_sup_pow_zero (hA : Antitone A) (hB : Antitone B) (h : r.lim A ≤ r.lim B) (q : ℕ) :
    Tendsto (fun q' => M.rel (A q') (B q ⊔ (P q).pow ι)) atTop (𝓝 0) := by
  rw [← ENNReal.iSup_eq_zero.1 ((r.rel hA hB).symm.trans (r.N.ree_100 h)) q]
  exact tendsto_atTop_iInf fun _ _ h => M.rel_monotone_left (hA h) _

theorem limit_comparison (hA : Antitone A) (hB : Antitone B) (h : ∀ q, ∃ q', A q' ≤ B q ⊔ (P q).pow ι) :
    r.lim A ≤ r.lim B := r.N.strict ((r.rel hA hB).trans (sum_nat_abs_coeff_eq_zero h))

theorem mono (hA : Antitone A) (hB : Antitone B) (h : ∀ q, A q ≤ B q) : r.lim A ≤ r.lim B :=
  r.limit_comparison hA hB fun q => ⟨q, (h q).trans le_sup_left⟩

theorem limit_eq_of_antitone_tail_eq (hA : Antitone A) (hB : Antitone B) (n : ℕ) (h : ∀ q, n ≤ q → A q = B q) :
    r.lim A = r.lim B :=
  le_antisymm (r.limit_comparison hA hB fun q => ⟨max n q, ((h _ (le_max_left n q)).le.trans
      (hB (le_max_right n q))).trans le_sup_left⟩)
    (r.limit_comparison hB hA fun q => ⟨max n q, ((h _ (le_max_left n q)).ge.trans
      (hA (le_max_right n q))).trans le_sup_left⟩)

include hP in
theorem sup_pow_eq_pow_sup (hA : Antitone A) : r.lim (fun q => A q ⊔ (P q).pow ι) = r.lim A :=
  le_antisymm (r.limit_comparison (power_dominating_sup hP hA).anti hA fun q => ⟨q, le_rfl⟩)
    (r.mono hA (power_dominating_sup hP hA).anti fun _ => le_sup_left)
end SubmoduleLimitModel

end Ari_102.weighted_tuple_condition
