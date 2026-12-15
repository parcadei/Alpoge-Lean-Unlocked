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
    (h : ∀ n, q ≤ n → f n = g n) : ⨅ n, f n = ⨅ n, g n :=
  le_antisymm (le_iInf fun n => iInf_le_of_le (max q n) ((h _ (le_max_left q n)).le.trans (hg (le_max_right q n))))
    (le_iInf fun n => iInf_le_of_le (max q n) ((h _ (le_max_left q n)).ge.trans (hf (le_max_right q n))))

variable (M) in
def sum_nat_abs_coeff_le (A B : ℕ → M.toint_102.Sub ι) : ℝ≥0∞ := ⨆ q, ⨅ q', M.rel (A q') (B q)

variable {A B C : ℕ → M.toint_102.Sub ι}

theorem sum_nat_abs_coeff_eq_zero (h : ∀ q, ∃ q', A q' ≤ B q) : sum_nat_abs_coeff_le M A B = 0 :=
  le_zero_iff.1 (iSup_le fun q => (h q).elim fun q' hq => iInf_le_of_le q' (M.ree_100 hq).le)

theorem coeff_bound_independent_of_basis {A' B' : ℕ → M.toint_102.Sub κ} (hA : Antitone A) (hA' : Antitone A')
    (h : ∀ q q', q ≤ q' → M.rel (A q') (B q) = M.rel (A' q') (B' q)) : sum_nat_abs_coeff_le M A B = sum_nat_abs_coeff_le M A' B' :=
  iSup_congr fun q => iinf_eq_of_antitone_tail_eq (fun _ _ h => M.rel_monotone_left (hA h) _)
    (fun _ _ h => M.rel_monotone_left (hA' h) _) q (h q)

theorem coefficient_distance_triangle (A B C : ℕ → M.toint_102.Sub ι) : sum_nat_abs_coeff_le M A C ≤ sum_nat_abs_coeff_le M A B + sum_nat_abs_coeff_le M B C := by
  refine iSup_le fun q => ?_
  refine le_trans ?_ (add_le_add le_rfl (le_iSup (fun q => ⨅ q', M.rel (B q') (C q)) q))
  rw [ENNReal.add_iInf]
  refine le_iInf fun q' => ?_
  refine le_trans ?_ (add_le_add (le_iSup (fun q => ⨅ q', M.rel (A q') (B q)) q') le_rfl)
  rw [ENNReal.iInf_add]
  exact le_iInf fun q'' => iInf_le_of_le q'' (M.rel_triangle_1 _ _ _)

theorem antitone_sum_additivity (hA : Antitone A) (hB : Antitone B) (hC : Antitone C) (hCB : ∀ q, C q ≤ B q)
    (hBA : ∀ q, B q ≤ A q) : sum_nat_abs_coeff_le M A C = sum_nat_abs_coeff_le M A B + sum_nat_abs_coeff_le M B C := by
  refine le_antisymm (coefficient_distance_triangle A B C) ?_
  refine (ENNReal.iSup_add_iSup_of_monotone (f := fun q => ⨅ q', M.rel (A q') (B q))
    (g := fun q => ⨅ q', M.rel (B q') (C q)) (fun _ _ h => iInf_mono fun _ => M.rel_antitone_right_1 _ (hB h))
    fun _ _ h => iInf_mono fun _ => M.rel_antitone_right_1 _ (hC h)).trans_le ?_
  refine iSup_mono fun q => le_iInf fun n => ?_
  have hq : q ≤ max q n := le_max_left q n
  refine (add_le_add (iInf_le _ (max q n)) (iInf_le _ (max q n))).trans
    (le_trans ?_ (M.rel_monotone_left (hA (le_max_right q n)) _))
  rw [← M.rel_sup_right_1 (A _) (C q),
    M.rel_add (le_inf le_sup_right (hCB q) : C q ≤ (A (max q n) ⊔ C q) ⊓ B q) inf_le_left, M.rel_inf_right]
  exact add_le_add (M.rel_monotone_left le_sup_left _)
    (M.rel_monotone_left (le_inf ((hBA _).trans le_sup_left) (hB hq)) _)

variable {P : ℕ → M.toint_102.Sub Unit} (hP : Antitone P)

theorem transported_relation_axioms : SubobjectDistanceAxioms (exists_bounded_rational_witness hP) fun S T => sum_nat_abs_coeff_le M (tow hP S) (tow hP T) where
  ree_100 h := sum_nat_abs_coeff_eq_zero fun q => ⟨q, tow_mono hP h q⟩
  rel_inf_right S T := coeff_bound_independent_of_basis (tower_matrix_structure hP S).anti (tower_matrix_structure hP S).anti fun q q' h => by
    rw [tower_inf]
    exact M.rel_eq_of_inf_eq (by rw [← inf_assoc, inf_eq_left.2 ((tower_matrix_structure hP S).anti h)])
  rel_add {_ _ S T U} h h' := antitone_sum_additivity (tower_matrix_structure hP S).anti (tower_matrix_structure hP T).anti (tower_matrix_structure hP U).anti
    (tow_mono hP h) (tow_mono hP h')
  rel_map t S T := coeff_bound_independent_of_basis (tower_matrix_structure hP _).anti (tower_matrix_structure hP S).anti fun q q' h => by
    rw [tower_map_sup, tower_matrix_preimage, sup_comm, M.rel_sup_left_of_le ((tower_matrix_structure hP T).anti h), M.rel_map_eq_rel_preimage]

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

theorem coe_localization_mk_eq_aeval_div (hA : Antitone A) : (mk' hP A).1 = shift_sample P A := by rw [mk', dite_eq_left hA]; rfl

include hP in
theorem differential_cover_transform : Nonempty (SubmoduleLimitModel M P) := by
  obtain ⟨N, φ, hφ⟩ := (RelativeSubmoduleMeasure.reindex_bounded_family _ _ (transported_relation_axioms hP)).exists_spanning_matrix_decomposition
  refine ⟨{ N := N, lim := fun A => φ.app _ (mk' hP A), rel := ?_, bot := ?_, sup := ?_, map := ?_, inf := ?_,
            comap := ?_ }⟩
  · intro ι _ A B hA hB
    refine (hφ ι _ _).trans (coeff_bound_independent_of_basis (tower_matrix_structure hP _).anti hA fun q q' h => ?_)
    rw [tower_of_shift_sample hP (coe_localization_mk_eq_aeval_div hP hA).symm, tower_of_shift_sample hP (coe_localization_mk_eq_aeval_div hP hB).symm, sup_comm,
      M.rel_sup_left_of_le ((span_insert_one_pow_mono (hP h)).trans le_sup_right)]
  · intro ι _
    rw [← φ.app_bot]
    exact congrArg _ (Subtype.ext ((coe_localization_mk_eq_aeval_div hP antitone_const).trans (shift_sample_bot P)))
  · intro ι _ A B hA hB
    rw [← φ.app_sup]
    refine congrArg _ (Subtype.ext ?_)
    rw [val_sup_1, coe_localization_mk_eq_aeval_div hP hA, coe_localization_mk_eq_aeval_div hP hB, ← shift_sample_sup]
    exact coe_localization_mk_eq_aeval_div hP (hA.sup hB)
  · intro ι κ _ _ t A hA
    rw [← φ.map_polynomial_action]
    refine congrArg _ (Subtype.ext ?_)
    rw [coe_map_eq_map_arithmetic_action, coe_localization_mk_eq_aeval_div hP hA, coe_localization_mk_eq_aeval_div hP fun _ _ h => map_monomial_1 t (hA h), shift_sample_map]
  · intro ι _ A B hA hB
    rw [← φ.app_inf]
    refine congrArg _ (Subtype.ext ?_)
    rw [inf_val, coe_localization_mk_eq_aeval_div hP hA.anti, coe_localization_mk_eq_aeval_div hP hB.anti, coe_localization_mk_eq_aeval_div hP (hA.log_quadratic_bound hB).anti, shift_sample_inf hA hB]
  · intro ι κ _ _ t B hB
    rw [← φ.matrix_identity_2]
    refine congrArg _ (Subtype.ext ?_)
    rw [transformed_submodule_carrier_eq_comap, coe_localization_mk_eq_aeval_div hP hB.anti, coe_localization_mk_eq_aeval_div hP (hB.exi_108 t).anti, shift_sample_comap t hB]

namespace SubmoduleLimitModel
variable (r : SubmoduleLimitModel M P)

theorem limit_le_add_card_mul (hA : Antitone A) (hB : Antitone B)
    (h : ∀ q, Tendsto (fun q' => M.rel (A q') (B q ⊔ (P q).pow ι)) atTop (𝓝 0)) : r.lim A ≤ r.lim B := by
  refine r.N.strict ?_
  rw [r.rel hA hB]
  exact le_zero_iff.1 (iSup_le fun q => ge_of_tendsto' (h q) fun q' => iInf_le _ q')

theorem tendsto_rel_sup_pow_zero (hA : Antitone A) (hB : Antitone B) (h : r.lim A ≤ r.lim B) (q : ℕ) :
    Tendsto (fun q' => M.rel (A q') (B q ⊔ (P q).pow ι)) atTop (𝓝 0) := by
  have h₀ : ⨅ q', M.rel (A q') (B q ⊔ (P q).pow ι) = 0 := le_zero_iff.1
    ((le_iSup (fun q => ⨅ q', M.rel (A q') (B q ⊔ (P q).pow ι)) q).trans
      ((r.rel hA hB).symm.trans (r.N.ree_100 h)).le)
  exact h₀ ▸ tendsto_atTop_iInf fun _ _ h => M.rel_monotone_left (hA h) _

theorem limit_comparison (hA : Antitone A) (hB : Antitone B) (h : ∀ q, ∃ q', A q' ≤ B q ⊔ (P q).pow ι) :
    r.lim A ≤ r.lim B := r.N.strict ((r.rel hA hB).trans (sum_nat_abs_coeff_eq_zero h))

theorem mono (hA : Antitone A) (hB : Antitone B) (h : ∀ q, A q ≤ B q) : r.lim A ≤ r.lim B :=
  r.limit_comparison hA hB fun q => ⟨q, (h q).trans le_sup_left⟩

theorem limit_eq_of_antitone_tail_eq (hA : Antitone A) (hB : Antitone B) (n : ℕ) (h : ∀ q, n ≤ q → A q = B q) :
    r.lim A = r.lim B :=
  le_antisymm
    (r.limit_comparison hA hB fun q => ⟨max n q, (h _ (le_max_left n q)).le.trans
      ((hB (le_max_right n q)).trans le_sup_left)⟩)
    (r.limit_comparison hB hA fun q => ⟨max n q, (h _ (le_max_left n q)).ge.trans
      ((hA (le_max_right n q)).trans le_sup_left)⟩)

include hP in
theorem sup_pow_eq_pow_sup (hA : Antitone A) : r.lim (fun q => A q ⊔ (P q).pow ι) = r.lim A :=
  le_antisymm (r.limit_comparison (power_dominating_sup hP hA).anti hA fun q => ⟨q, le_rfl⟩)
    (r.mono hA (power_dominating_sup hP hA).anti fun _ => le_sup_left)
end SubmoduleLimitModel

end Ari_102.weighted_tuple_condition
