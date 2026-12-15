module
public import P.ExistsBoundAfterMatrixMap_M77363

@[expose] public section

open Filter Topology
open scoped ENNReal
noncomputable section
namespace Ari_102.weighted_tuple_condition
open int_102 int_102.Sub
variable {N : CommensurableSublatticeFamily.{0} ℤ} {ι κ : Type} [Fintype ι] [Fintype κ]

private theorem relative_measure_sup_le {M : RelativeSubmoduleMeasure.{0} ℤ} (X Y Z : M.toint_102.Sub ι) : M.rel X (Y ⊔ Z) ≤ M.rel X Y := by
  simpa [M.ree_100 (le_sup_left : Y ≤ Y ⊔ Z)] using M.rel_triangle_1 X Y (Y ⊔ Z)

variable (N ι) in
structure AntitoneMajorant where
  a : ℕ → N.L ι
  anti : Antitone a
  ge : ∀ q : ℕ, scaled_sublattice N q ι ≤ a q

namespace AntitoneMajorant
variable (A B : AntitoneMajorant N ι) (C : AntitoneMajorant N κ)

theorem projected_matrix_family_spec : PowerDominatingFiltration (exists_valuation_adapted_coordinates N) fun q => (A.a q).1 :=
  ⟨fun _ _ h => A.anti h, fun q => (adapted_pow_eq_sublattice q).le.trans (A.ge q)⟩

def antitone_majorant_of_sequence (a : ℕ → N.L ι) (h : Antitone a) : AntitoneMajorant N ι where
  a q := a q ⊔ scaled_sublattice N q ι
  anti _ _ hq := sup_le_sup (h hq) (sublattice_at_level_antitone (Nat.cast_le.2 hq))
  ge _ := le_sup_right

def box_parametrization_bot : AntitoneMajorant N ι := ⟨fun q => scaled_sublattice N q ι, fun _ _ hq => sublattice_at_level_antitone (Nat.cast_le.2 hq), fun _ => le_rfl⟩

def antitone_envelope (D : N.L ι) : AntitoneMajorant N ι :=
  ⟨fun q => A.a q ⊔ D, fun _ _ hq => sup_le_sup_right (A.anti hq) D, fun q => (A.ge q).trans le_sup_left⟩

def antitone_majorant_of_steps {s : ℕ → N.toint_102.Sub ι} (hs : PowerDominatingFiltration (exists_valuation_adapted_coordinates N) s) (mem : ∀ q, s q ∈ N.L ι) : AntitoneMajorant N ι :=
  ⟨fun q => ⟨s q, mem q⟩, hs.anti, fun q => Subtype.coe_le_coe.1 ((adapted_pow_eq_sublattice q).ge.trans (hs.ge q))⟩

theorem power_dominating_map_sup (t : Matrix κ ι ℤ) : PowerDominatingFiltration (exists_valuation_adapted_coordinates N) fun q => (A.a q).1.map t ⊔ (C.a q).1 :=
  ⟨fun _ _ h => sup_le_sup (map_monomial_1 t (A.projected_matrix_family_spec.anti h)) (C.projected_matrix_family_spec.anti h), fun q => le_sup_of_le_right (C.projected_matrix_family_spec.ge q)⟩

def matrix_majorant (t : Matrix κ ι ℤ) : AntitoneMajorant N κ :=
  antitone_majorant_of_steps (A.power_dominating_map_sup C t) fun q => N.map_sup_mem t _ (A.a q).2 _ (C.a q).2

def presentation_condition_combine (t : Matrix κ ι ℤ) : AntitoneMajorant N ι :=
  antitone_majorant_of_steps (A.projected_matrix_family_spec.log_quadratic_bound (C.projected_matrix_family_spec.exi_108 t)) fun q => N.inf_matrix_preimage t _ (A.a q).2 _ (C.a q).2

variable (r : SubmoduleLimitModel N.toRelativeSubmoduleMeasure (exists_valuation_adapted_coordinates N))

def uniform_bound_of_projective_generators : r.N.toint_102.Sub ι := r.lim fun q => (A.a q).1

theorem majorant_value_eq_limit (a : ℕ → N.L ι) (h : Antitone a) : (antitone_majorant_of_sequence a h).uniform_bound_of_projective_generators r = r.lim fun q => (a q).1 := by
  have e := SubmoduleLimitModel.sup_pow_eq_pow_sup valuation_coordinates_antitone r (A := fun q => (a q).1) fun _ _ hq => h hq
  simp only [adapted_pow_eq_sublattice] at e
  exact e

theorem projective_bound_bot : (box_parametrization_bot : AntitoneMajorant N ι).uniform_bound_of_projective_generators r = ⊥ := by
  have e := SubmoduleLimitModel.sup_pow_eq_pow_sup valuation_coordinates_antitone r (A := fun _ => (⊥ : N.toint_102.Sub ι)) antitone_const
  simp only [bot_sup_eq, adapted_pow_eq_sublattice, r.bot] at e
  exact e

theorem generator_bound_sup_initial (D : N.L ι) : (A.antitone_envelope D).uniform_bound_of_projective_generators r = A.uniform_bound_of_projective_generators r ⊔ exists_map_of_aeval_eq_zero_iff r D.1 :=
  r.sup A.projected_matrix_family_spec.anti antitone_const

theorem generator_map_sup (t : Matrix κ ι ℤ) : (A.matrix_majorant C t).uniform_bound_of_projective_generators r = (A.uniform_bound_of_projective_generators r).map t ⊔ C.uniform_bound_of_projective_generators r :=
  (r.sup (fun _ _ h => map_monomial_1 t (A.projected_matrix_family_spec.anti h)) C.projected_matrix_family_spec.anti).trans
    (congrArg (· ⊔ C.uniform_bound_of_projective_generators r) (r.map t A.projected_matrix_family_spec.anti))

theorem generator_inf_transform (t : Matrix κ ι ℤ) : (A.presentation_condition_combine C t).uniform_bound_of_projective_generators r = A.uniform_bound_of_projective_generators r ⊓ (C.uniform_bound_of_projective_generators r).exi_108 t :=
  (r.inf A.projected_matrix_family_spec (C.projected_matrix_family_spec.exi_108 t)).trans (congrArg (A.uniform_bound_of_projective_generators r ⊓ ·) (r.comap t C.projected_matrix_family_spec))

theorem shift_antitone (s : ℝ) : Antitone fun q => N.shift s ι (A.a q) := (N.shift s ι).monotone.comp_antitone A.anti

def threshold_submodule (s : ℝ) : r.N.toint_102.Sub ι := r.lim fun q => (N.shift s ι (A.a q)).1

variable {A B} in
theorem threshold_submodule_le_of_uniform_bound_le (s : ℝ) (h : A.uniform_bound_of_projective_generators r ≤ B.uniform_bound_of_projective_generators r) : A.threshold_submodule r s ≤ B.threshold_submodule r s := by
  refine r.limit_le_add_card_mul (A.shift_antitone s) (B.shift_antitone s) fun q => ?_
  have t := r.tendsto_rel_sup_pow_zero A.projected_matrix_family_spec.anti B.projected_matrix_family_spec.anti h q
  rw [B.projected_matrix_family_spec.sup_pow_eq_pow_sup q] at t
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds t (fun _ => bot_le) fun _ => ?_
  exact (relative_measure_sup_le _ _ _).trans (N.rel_shift_shift s ι _ _).le

theorem exists_prime_rich_interval (D : N.L ι) : ∃ b ∈ N.L ι, exists_map_of_aeval_eq_zero_iff r b = A.uniform_bound_of_projective_generators r ⊔ exists_map_of_aeval_eq_zero_iff r D.1 := by
  have anti := (A.antitone_envelope D).projected_matrix_family_spec.anti
  obtain ⟨b, hb, le, lim⟩ :=
    derivative_power_expansion (fun n => ((A.antitone_envelope D).a n).2) anti D fun _ => Subtype.coe_le_coe.2 le_sup_right
  refine ⟨b, hb, (le_antisymm (r.mono antitone_const anti le)
    (r.limit_le_add_card_mul anti antitone_const fun q => ?_)).trans (A.generator_bound_sup_initial r D)⟩
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds lim (fun _ => bot_le)
    fun _ => relative_measure_sup_le _ _ _

theorem rel_eq_isup_sup : r.N.rel (A.uniform_bound_of_projective_generators r) (B.uniform_bound_of_projective_generators r) = ⨆ φ : ℕ, r.N.rel (A.uniform_bound_of_projective_generators r) (B.uniform_bound_of_projective_generators r ⊔ exists_map_of_aeval_eq_zero_iff r (N.sublattice_at_level φ ι)) := by
  refine le_antisymm ((r.rel A.projected_matrix_family_spec.anti B.projected_matrix_family_spec.anti).trans_le (iSup_le fun q => le_iSup_of_le q ?_))
    (iSup_le fun _ => relative_measure_sup_le _ _ _)
  have hB : Antitone fun q' => (B.a q').1 ⊔ N.sublattice_at_level q ι := fun _ _ h => sup_le_sup_right (B.projected_matrix_family_spec.anti h) _
  have e : B.uniform_bound_of_projective_generators r ⊔ exists_map_of_aeval_eq_zero_iff r (N.sublattice_at_level q ι) = r.lim fun q' => (B.a q').1 ⊔ N.sublattice_at_level q ι :=
    (r.sup B.projected_matrix_family_spec.anti antitone_const).symm
  rw [e]
  refine le_of_le_of_eq (le_iSup_of_le q (le_of_eq ?_)) (r.rel A.projected_matrix_family_spec.anti hB).symm
  beta_reduce
  rw [adapted_pow_eq_sublattice, sup_assoc, sup_idem]
end AntitoneMajorant

variable (r : SubmoduleLimitModel N.toRelativeSubmoduleMeasure (exists_valuation_adapted_coordinates N))

theorem sup_closed_majorant_range : SupClosed (Set.range fun A : AntitoneMajorant N ι => A.uniform_bound_of_projective_generators r) := by
  rintro _ ⟨A, rfl⟩ _ ⟨B, rfl⟩
  exact ⟨AntitoneMajorant.antitone_majorant_of_sequence (fun q => A.a q ⊔ B.a q) fun _ _ h => sup_le_sup (A.anti h) (B.anti h),
    (AntitoneMajorant.majorant_value_eq_limit r _ _).trans (r.sup A.projected_matrix_family_spec.anti B.projected_matrix_family_spec.anti)⟩

theorem inf_closed_majorant_range : InfClosed (Set.range fun A : AntitoneMajorant N ι => A.uniform_bound_of_projective_generators r) := by
  rintro _ ⟨A, rfl⟩ _ ⟨B, rfl⟩
  exact ⟨⟨fun q => A.a q ⊓ B.a q, fun _ _ h => inf_le_inf (A.anti h) (B.anti h), fun q => le_inf (A.ge q) (B.ge q)⟩,
    r.inf A.projected_matrix_family_spec B.projected_matrix_family_spec⟩

def imC (ι : Type) [Fintype ι] : Sublattice (r.N.toint_102.Sub ι) :=
  ⟨Set.range fun A : AntitoneMajorant N ι => A.uniform_bound_of_projective_generators r, sup_closed_majorant_range r, inf_closed_majorant_range r⟩

private theorem initial_term_mem_image (D : N.L ι) : exists_map_of_aeval_eq_zero_iff r D.1 ∈ imC r ι :=
  ⟨_, AntitoneMajorant.majorant_value_eq_limit r (fun _ => D) antitone_const⟩

theorem map_mem_image (t : Matrix κ ι ℤ) {S : r.N.toint_102.Sub ι} (hS : S ∈ imC r ι) : S.map t ∈ imC r κ := by
  obtain ⟨A, rfl⟩ := hS
  exact ⟨A.matrix_majorant AntitoneMajorant.box_parametrization_bot t, (A.generator_map_sup _ r t).trans (by rw [AntitoneMajorant.projective_bound_bot, sup_bot_eq])⟩

open Classical in
def exists_uniform_valuation_bound_of_is_algebraic (t : ℝ) (S : r.N.toint_102.Sub ι) : r.N.toint_102.Sub ι :=
  if h : ∃ A : AntitoneMajorant N ι, A.uniform_bound_of_projective_generators r = S then h.choose.threshold_submodule r (-t) else S

theorem dual_threshold_eq_neg (t : ℝ) (A : AntitoneMajorant N ι) : exists_uniform_valuation_bound_of_is_algebraic r t (A.uniform_bound_of_projective_generators r) = A.threshold_submodule r (-t) := by
  have h : ∃ B : AntitoneMajorant N ι, B.uniform_bound_of_projective_generators r = A.uniform_bound_of_projective_generators r := ⟨A, rfl⟩
  simp only [exists_uniform_valuation_bound_of_is_algebraic, h, ↓reduceDIte]
  exact le_antisymm (AntitoneMajorant.threshold_submodule_le_of_uniform_bound_le r _ h.choose_spec.le) (AntitoneMajorant.threshold_submodule_le_of_uniform_bound_le r _ h.choose_spec.ge)

private theorem lim_shifted_sublattice_eq_bot (c : ℝ) : r.lim (fun q : ℕ => N.sublattice_at_level (q - c) ι) = ⊥ := by
  refine le_bot_iff.1 ((r.limit_comparison (fun _ _ h => sublattice_at_level_antitone (sub_le_sub_right (Nat.cast_le.2 h) c))
    antitone_const fun q => ⟨q + ⌈c⌉₊, ?_⟩).trans_eq (r.bot ι))
  rw [bot_sup_eq, adapted_pow_eq_sublattice]
  exact sublattice_at_level_antitone (show (q : ℝ) ≤ ((q + ⌈c⌉₊ : ℕ) : ℝ) - c by push_cast; linarith [Nat.le_ceil c])

theorem initial_term_neg_shift (t : ℝ) (A : N.L ι) : exists_uniform_valuation_bound_of_is_algebraic r t (exists_map_of_aeval_eq_zero_iff r A.1) = exists_map_of_aeval_eq_zero_iff r (N.shift (-t) ι A).1 := by
  have e : exists_map_of_aeval_eq_zero_iff r A.1 = (AntitoneMajorant.antitone_majorant_of_sequence (fun _ => A) antitone_const).uniform_bound_of_projective_generators r := (AntitoneMajorant.majorant_value_eq_limit r _ _).symm
  rw [e, dual_threshold_eq_neg]
  refine (congrArg r.lim (funext fun q => shift_join_scaled_sublattice (-t) q A)).trans
    ((r.sup antitone_const fun _ _ h => sublattice_at_level_antitone (sub_le_sub_right (Nat.cast_le.2 h) _)).trans ?_)
  rw [lim_shifted_sublattice_eq_bot, sup_bot_eq]
  rfl

theorem scaled_power_eq_sup (φ : ℝ) : exists_uniform_valuation_bound_of_is_algebraic r φ ((exists_map_of_aeval_eq_zero_iff r N.o).pow ι) = exists_map_of_aeval_eq_zero_iff r (N.sublattice_at_level φ ι) := by
  rw [← initial_term_pow]
  exact initial_term_neg_shift r φ ⟨_, N.mem_valuation_subring_of_is_integral_2 ι⟩

theorem shift_sup_initial (t φ : ℝ) (A : AntitoneMajorant N ι) :
    exists_uniform_valuation_bound_of_is_algebraic r t (A.uniform_bound_of_projective_generators r) ⊔ exists_map_of_aeval_eq_zero_iff r (N.sublattice_at_level φ ι) = exists_uniform_valuation_bound_of_is_algebraic r t (A.uniform_bound_of_projective_generators r ⊔ exists_map_of_aeval_eq_zero_iff r (N.sublattice_at_level (φ - t) ι)) := by
  have e := A.generator_bound_sup_initial r (scaled_sublattice N (φ - t) ι)
  rw [scaled_sublattice_val] at e
  rw [← e, dual_threshold_eq_neg, dual_threshold_eq_neg]
  refine (r.sup (A.shift_antitone (-t)) antitone_const).symm.trans (congrArg r.lim (funext fun q => ?_))
  refine Eq.trans ?_ (shift_join_scaled_sublattice (-t) (φ - t) (A.a q)).symm
  rw [sub_neg_eq_add, sub_add_cancel]

variable (h : N.SublatticeShiftAndTailConditions)
include h

theorem exists_endomorphism_eventually_congruent (S : ℕ → r.N.toint_102.Sub ι) (hS : ∀ n, S n ∈ matrix_sublattice r h ι)
    (step : ∀ n, S n = S (n + 1) ⊔ exists_map_of_aeval_eq_zero_iff r (N.sublattice_at_level n ι)) : ∃ T ∈ imC r ι, ∀ n : ℕ, T ⊔ exists_map_of_aeval_eq_zero_iff r (N.sublattice_at_level n ι) = S n := by
  choose D hD e using hS
  have key : ∀ n, D n = D (n + 1) ⊔ N.sublattice_at_level n ι := fun n => by
    have m := (N.L ι).sup_mem (hD (n + 1)) (sublattice_at_level_mem (n : ℝ))
    have e' : exists_map_of_aeval_eq_zero_iff r (D n) = exists_map_of_aeval_eq_zero_iff r (D (n + 1) ⊔ N.sublattice_at_level n ι) := by rw [initial_term_sup, e, e]; exact step n
    exact le_antisymm ((initial_term_le_iff r (measure_condition_of_bounded_sum h m)).1 e'.le) ((initial_term_le_iff r (measure_condition_of_bounded_sum h (hD n))).1 e'.ge)
  have ge : ∀ n : ℕ, N.sublattice_at_level n ι ≤ D n := fun n => by rw [key n]; exact le_sup_right
  have anti : Antitone D := antitone_nat_of_succ_le fun n => by rw [key n]; exact le_sup_left
  refine ⟨(AntitoneMajorant.antitone_majorant_of_steps (s := D) ⟨anti, fun q => (adapted_pow_eq_sublattice q).trans_le (ge q)⟩ hD).uniform_bound_of_projective_generators r, ⟨_, rfl⟩, fun n => ?_⟩
  have tail : ∀ q, n ≤ q → D q ⊔ N.sublattice_at_level n ι = D n := fun q hq => by
    induction q, hq using Nat.le_induction with
    | base => exact sup_eq_left.2 (ge n)
    | succ q hq ih =>
      rw [← ih, key q, sup_assoc, sup_eq_right.2 (sublattice_at_level_antitone (Nat.cast_le.2 hq) : N.sublattice_at_level q ι ≤ N.sublattice_at_level n ι)]
  rw [← e n]
  exact (r.sup anti antitone_const).symm.trans
    (r.limit_eq_of_antitone_tail_eq (fun _ _ hab => sup_le_sup_right (anti hab) _) antitone_const n tail)

def ofl_100 : Closed_1 where
  toCommensurableSublatticeFamily := norm r h
  C ι _ := imC r ι
  matrix_card_le ι _ := by
    rintro _ ⟨D, hD, rfl⟩
    exact initial_term_mem_image r ⟨D, hD⟩
  bot_mem' ι _ := ⟨AntitoneMajorant.box_parametrization_bot, AntitoneMajorant.projective_bound_bot r⟩
  matrix_mem_1 t _ := map_mem_image r t
  subspace_correspondence_inf_matrix t := by
    rintro _ ⟨A, rfl⟩ _ ⟨B, rfl⟩
    exact ⟨A.presentation_condition_combine B t, A.generator_inf_transform B r t⟩
  matrix_mem_closed S hS T hT := by
    classical
    rw [sum_index_submodule_eq_sup]
    exact (imC r _).sup_mem (map_mem_image r _ hS) (map_mem_image r _ hT)
  exists_uniform_valuation_bound_of_is_algebraic t _ _ := exists_uniform_valuation_bound_of_is_algebraic r t
  iterate_mem_ratio_closure t ι _ := by
    rintro _ ⟨A, rfl⟩
    show exists_uniform_valuation_bound_of_is_algebraic r t (A.uniform_bound_of_projective_generators r) ∈ imC r ι
    rw [dual_threshold_eq_neg]
    exact ⟨_, AntitoneMajorant.majorant_value_eq_limit r _ (A.shift_antitone (-t))⟩
  matrix_family_identity t ι _ S := by
    obtain ⟨D, rfl⟩ := (finite_order_iso r h ι).surjective S
    show exists_uniform_valuation_bound_of_is_algebraic r t (finite_order_iso r h ι D).1 = (coordinate_sublattice_order_iso r h (-t) ι (finite_order_iso r h ι D)).1
    rw [embedding_commutes_shift, order_iso_underlying, order_iso_underlying]
    exact initial_term_neg_shift r t D
  ackermann_iterate_bound t ht ι _ := by
    rintro _ ⟨A, rfl⟩
    show exists_uniform_valuation_bound_of_is_algebraic r t (A.uniform_bound_of_projective_generators r) ≤ A.uniform_bound_of_projective_generators r
    rw [dual_threshold_eq_neg]
    exact r.mono (A.shift_antitone _) A.projected_matrix_family_spec.anti fun q =>
      (h.chain t ht ι _).trans_eq (by rw [← N.shift_add, add_neg_cancel, shift_zero_eq_value])
  shift_sup_initial t φ ι _ := by
    rintro _ ⟨A, rfl⟩
    dsimp only [norm]
    rw [scaled_power_eq_sup, scaled_power_eq_sup]
    exact shift_sup_initial r t φ A
  matrix_mem φ ι _ := by
    rintro _ ⟨A, rfl⟩
    obtain ⟨b, hb, e⟩ := A.exists_prime_rich_interval r (scaled_sublattice N φ ι)
    exact ⟨b, hb, e.trans (congrArg _ (scaled_power_eq_sup r φ).symm)⟩
  relative_measure_eq_of_le := by
    rintro ι _ _ ⟨A, rfl⟩ _ ⟨B, rfl⟩
    show r.N.rel (A.uniform_bound_of_projective_generators r) (B.uniform_bound_of_projective_generators r) = ⨆ φ : ℕ, r.N.rel (A.uniform_bound_of_projective_generators r ⊔ B.uniform_bound_of_projective_generators r ⊔ exists_uniform_valuation_bound_of_is_algebraic r φ ((exists_map_of_aeval_eq_zero_iff r N.o).pow ι))
      (B.uniform_bound_of_projective_generators r ⊔ exists_uniform_valuation_bound_of_is_algebraic r φ ((exists_map_of_aeval_eq_zero_iff r N.o).pow ι))
    refine (A.rel_eq_isup_sup B r).trans (iSup_congr fun φ => ?_)
    rw [scaled_power_eq_sup, sup_assoc, RelativeSubmoduleMeasure.rel_sup_right_1]
  limit S hS step := by
    dsimp only [norm] at hS step ⊢
    simp only [scaled_power_eq_sup] at step ⊢
    exact exists_endomorphism_eventually_congruent r h S hS step
  tails := by
    rintro ι _ _ ⟨D, hD, rfl⟩
    dsimp only [norm]
    refine Tendsto.congr (fun φ => ?_) (h.tails D hD)
    rw [scaled_power_eq_sup, scaled_power_eq_sup, rel_initial_term_eq r _ (measure_condition_of_bounded_sum h (sublattice_at_level_mem _)), rel_initial_term_eq r _ (measure_condition_of_bounded_sum h hD)]

end Ari_102.weighted_tuple_condition
