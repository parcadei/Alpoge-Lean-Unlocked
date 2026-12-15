module

public import P.ExistsBoundAfterMatrixMap_M77363

@[expose] public section

open Filter Topology
open scoped ENNReal
noncomputable section
namespace Ari_102.weighted_tuple_condition
open int_102 int_102.Sub
variable {N : CommensurableSublatticeFamily.{0} ℤ} {ι κ : Type} [Fintype ι] [Fintype κ]

variable (N ι) in
structure AntitoneMajorant where
  a : ℕ → N.L ι
  anti : Antitone a
  ge : ∀ q : ℕ, scaled_sublattice N q ι ≤ a q

namespace AntitoneMajorant
variable (A B : AntitoneMajorant N ι) (C : AntitoneMajorant N κ)

theorem projected_matrix_family_spec : PowerDominatingFiltration (exists_valuation_adapted_coordinates N) fun q => (A.a q).1 := ⟨A.anti, fun q => (adapted_pow_eq_sublattice q).trans_le (A.ge q)⟩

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
  ⟨fun _ _ hq => sup_le_sup (map_monomial_1 t (A.projected_matrix_family_spec.anti hq)) (C.projected_matrix_family_spec.anti hq),
    fun q => (C.projected_matrix_family_spec.ge q).trans le_sup_right⟩

def matrix_majorant (t : Matrix κ ι ℤ) : AntitoneMajorant N κ :=
  antitone_majorant_of_steps (A.power_dominating_map_sup C t) fun q => N.map_sup_mem t _ (A.a q).2 _ (C.a q).2

def presentation_condition_combine (t : Matrix κ ι ℤ) : AntitoneMajorant N ι :=
  antitone_majorant_of_steps (A.projected_matrix_family_spec.log_quadratic_bound (C.projected_matrix_family_spec.exi_108 t)) fun q => N.inf_matrix_preimage t _ (A.a q).2 _ (C.a q).2

variable (r : SubmoduleLimitModel N.toRelativeSubmoduleMeasure (exists_valuation_adapted_coordinates N))

def uniform_bound_of_projective_generators : r.N.toint_102.Sub ι := r.lim fun q => (A.a q).1

theorem majorant_value_eq_limit (a : ℕ → N.L ι) (h : Antitone a) : (antitone_majorant_of_sequence a h).uniform_bound_of_projective_generators r = r.lim fun q => (a q).1 := by
  rw [← r.sup_pow_eq_pow_sup valuation_coordinates_antitone (A := fun q => (a q).1) h]
  simp only [adapted_pow_eq_sublattice]
  rfl

theorem projective_bound_bot : (box_parametrization_bot : AntitoneMajorant N ι).uniform_bound_of_projective_generators r = ⊥ := by
  rw [← r.bot, ← r.sup_pow_eq_pow_sup valuation_coordinates_antitone antitone_const]
  simp only [adapted_pow_eq_sublattice, bot_sup_eq]
  rfl

theorem generator_bound_sup_initial (D : N.L ι) : (A.antitone_envelope D).uniform_bound_of_projective_generators r = A.uniform_bound_of_projective_generators r ⊔ exists_map_of_aeval_eq_zero_iff r D.1 := r.sup A.projected_matrix_family_spec.anti antitone_const

theorem generator_map_sup (t : Matrix κ ι ℤ) : (A.matrix_majorant C t).uniform_bound_of_projective_generators r = (A.uniform_bound_of_projective_generators r).map t ⊔ C.uniform_bound_of_projective_generators r := by
  rw [uniform_bound_of_projective_generators, uniform_bound_of_projective_generators, uniform_bound_of_projective_generators, ← r.map t A.projected_matrix_family_spec.anti]
  exact r.sup (fun _ _ hq => map_monomial_1 t (A.projected_matrix_family_spec.anti hq)) C.projected_matrix_family_spec.anti

theorem generator_inf_transform (t : Matrix κ ι ℤ) : (A.presentation_condition_combine C t).uniform_bound_of_projective_generators r = A.uniform_bound_of_projective_generators r ⊓ (C.uniform_bound_of_projective_generators r).exi_108 t := by
  rw [uniform_bound_of_projective_generators, uniform_bound_of_projective_generators, uniform_bound_of_projective_generators, ← r.comap t C.projected_matrix_family_spec]
  exact r.inf A.projected_matrix_family_spec (C.projected_matrix_family_spec.exi_108 t)

theorem shift_antitone (s : ℝ) : Antitone fun q => N.shift s ι (A.a q) := fun _ _ hq => (N.shift s ι).monotone (A.anti hq)

def threshold_submodule (s : ℝ) : r.N.toint_102.Sub ι := r.lim fun q => (N.shift s ι (A.a q)).1

variable {A B} in
theorem threshold_submodule_le_of_uniform_bound_le (s : ℝ) (h : A.uniform_bound_of_projective_generators r ≤ B.uniform_bound_of_projective_generators r) : A.threshold_submodule r s ≤ B.threshold_submodule r s := by
  refine r.limit_le_add_card_mul (A.shift_antitone s) (B.shift_antitone s) fun q => ?_
  refine RelativeSubmoduleMeasure.SquareCornerBounds.square_corner_bounds_of_tendsto_zero (r.tendsto_rel_sup_pow_zero A.projected_matrix_family_spec.anti B.projected_matrix_family_spec.anti h q) (.of_forall fun q' => ?_)
  rw [B.projected_matrix_family_spec.sup_pow_eq_pow_sup, ← N.rel_shift_shift s]
  exact N.rel_antitone_right_1 _ le_sup_left

theorem exists_prime_rich_interval (D : N.L ι) : ∃ b ∈ N.L ι, exists_map_of_aeval_eq_zero_iff r b = A.uniform_bound_of_projective_generators r ⊔ exists_map_of_aeval_eq_zero_iff r D.1 := by
  obtain ⟨b, hb, le, lim⟩ := derivative_power_expansion (fun q => ((A.antitone_envelope D).a q).2) (A.antitone_envelope D).projected_matrix_family_spec.anti D fun _ => le_sup_right
  refine ⟨b, hb, ?_⟩
  rw [← generator_bound_sup_initial]
  exact le_antisymm (r.mono antitone_const (A.antitone_envelope D).projected_matrix_family_spec.anti le)
    (r.limit_le_add_card_mul (A.antitone_envelope D).projected_matrix_family_spec.anti antitone_const fun q =>
      RelativeSubmoduleMeasure.SquareCornerBounds.square_corner_bounds_of_tendsto_zero lim (.of_forall fun _ => N.rel_antitone_right_1 _ le_sup_left))

theorem rel_eq_isup_sup : r.N.rel (A.uniform_bound_of_projective_generators r) (B.uniform_bound_of_projective_generators r) = ⨆ φ : ℕ, r.N.rel (A.uniform_bound_of_projective_generators r) (B.uniform_bound_of_projective_generators r ⊔ exists_map_of_aeval_eq_zero_iff r (N.sublattice_at_level φ ι)) := by
  refine le_antisymm ?_ (iSup_le fun φ => r.N.rel_antitone_right_1 _ le_sup_left)
  rw [uniform_bound_of_projective_generators, uniform_bound_of_projective_generators, r.rel A.projected_matrix_family_spec.anti B.projected_matrix_family_spec.anti]
  refine iSup_mono fun q => ?_
  rw [exists_map_of_aeval_eq_zero_iff, ← r.sup B.projected_matrix_family_spec.anti antitone_const,
    r.rel A.projected_matrix_family_spec.anti fun _ _ h => sup_le_sup_right (B.projected_matrix_family_spec.anti h) _]
  refine le_iSup_of_le q (iInf_mono fun q' => N.rel_antitone_right_1 _ ?_)
  simp only [adapted_pow_eq_sublattice, sup_assoc, sup_idem, le_refl]
end AntitoneMajorant

variable (r : SubmoduleLimitModel N.toRelativeSubmoduleMeasure (exists_valuation_adapted_coordinates N))

theorem sup_closed_majorant_range : SupClosed (Set.range fun A : AntitoneMajorant N ι => A.uniform_bound_of_projective_generators r) := by
  classical
  rintro _ ⟨A, rfl⟩ _ ⟨B, rfl⟩
  exact ⟨A.matrix_majorant B 1, by simp only [AntitoneMajorant.generator_map_sup, Sub.map_one_1]⟩

theorem inf_closed_majorant_range : InfClosed (Set.range fun A : AntitoneMajorant N ι => A.uniform_bound_of_projective_generators r) := by
  classical
  rintro _ ⟨A, rfl⟩ _ ⟨B, rfl⟩
  exact ⟨A.presentation_condition_combine B 1, by simp only [AntitoneMajorant.generator_inf_transform, comap_valuation_eq_one_iff_3]⟩

def imC (ι : Type) [Fintype ι] : Sublattice (r.N.toint_102.Sub ι) :=
  ⟨Set.range fun A : AntitoneMajorant N ι => A.uniform_bound_of_projective_generators r, sup_closed_majorant_range r, inf_closed_majorant_range r⟩

theorem map_mem_image (t : Matrix κ ι ℤ) {S : r.N.toint_102.Sub ι} (hS : S ∈ imC r ι) : S.map t ∈ imC r κ := by
  obtain ⟨A, rfl⟩ := hS
  exact ⟨A.matrix_majorant .box_parametrization_bot t, by simp only [AntitoneMajorant.generator_map_sup, AntitoneMajorant.projective_bound_bot, sup_bot_eq]⟩

open Classical in
def exists_uniform_valuation_bound_of_is_algebraic (t : ℝ) (S : r.N.toint_102.Sub ι) : r.N.toint_102.Sub ι :=
  if h : ∃ A : AntitoneMajorant N ι, A.uniform_bound_of_projective_generators r = S then h.choose.threshold_submodule r (-t) else S

theorem dual_threshold_eq_neg (t : ℝ) (A : AntitoneMajorant N ι) : exists_uniform_valuation_bound_of_is_algebraic r t (A.uniform_bound_of_projective_generators r) = A.threshold_submodule r (-t) := by
  have h : ∃ B : AntitoneMajorant N ι, B.uniform_bound_of_projective_generators r = A.uniform_bound_of_projective_generators r := ⟨A, rfl⟩
  rw [exists_uniform_valuation_bound_of_is_algebraic, dite_eq_left h]
  exact le_antisymm (AntitoneMajorant.threshold_submodule_le_of_uniform_bound_le r _ h.choose_spec.le) (AntitoneMajorant.threshold_submodule_le_of_uniform_bound_le r _ h.choose_spec.ge)

theorem initial_term_neg_shift (t : ℝ) (A : N.L ι) : exists_uniform_valuation_bound_of_is_algebraic r t (exists_map_of_aeval_eq_zero_iff r A.1) = exists_map_of_aeval_eq_zero_iff r (N.shift (-t) ι A).1 := by
  let B : AntitoneMajorant N ι := .antitone_majorant_of_sequence (fun _ => A) antitone_const
  rw [show exists_map_of_aeval_eq_zero_iff r A.1 = B.uniform_bound_of_projective_generators r from (AntitoneMajorant.majorant_value_eq_limit r _ _).symm, dual_threshold_eq_neg]
  have e : ∀ q : ℕ, (N.shift (-t) ι (B.a q)).1 = (N.shift (-t) ι A).1 ⊔ N.sublattice_at_level (q - -t) ι :=
    fun q => shift_join_scaled_sublattice _ _ A
  refine le_antisymm (r.limit_comparison (B.shift_antitone _) antitone_const fun q => ⟨q + ⌈-t⌉₊, ?_⟩)
    (r.mono antitone_const (B.shift_antitone _) fun q => le_sup_left.trans (e q).ge)
  rw [e, adapted_pow_eq_sublattice]
  refine sup_le_sup_left (sublattice_at_level_antitone ?_) _
  push_cast
  linarith [Nat.le_ceil (-t)]

theorem scaled_power_eq_sup (φ : ℝ) : exists_uniform_valuation_bound_of_is_algebraic r φ ((exists_map_of_aeval_eq_zero_iff r N.o).pow ι) = exists_map_of_aeval_eq_zero_iff r (N.sublattice_at_level φ ι) := by
  rw [← initial_term_pow]
  exact initial_term_neg_shift r φ ⟨_, N.mem_valuation_subring_of_is_integral_2 ι⟩

theorem shift_sup_initial (t φ : ℝ) (A : AntitoneMajorant N ι) :
    exists_uniform_valuation_bound_of_is_algebraic r t (A.uniform_bound_of_projective_generators r) ⊔ exists_map_of_aeval_eq_zero_iff r (N.sublattice_at_level φ ι) = exists_uniform_valuation_bound_of_is_algebraic r t (A.uniform_bound_of_projective_generators r ⊔ exists_map_of_aeval_eq_zero_iff r (N.sublattice_at_level (φ - t) ι)) := by
  rw [← scaled_sublattice_val (φ - t), ← AntitoneMajorant.generator_bound_sup_initial, dual_threshold_eq_neg, dual_threshold_eq_neg, AntitoneMajorant.threshold_submodule, AntitoneMajorant.threshold_submodule, exists_map_of_aeval_eq_zero_iff,
    ← r.sup (A := fun q => (N.shift (-t) ι (A.a q)).1) (A.shift_antitone _) antitone_const]
  refine congrArg _ (funext fun q => ?_)
  rw [show (A.antitone_envelope (scaled_sublattice N (φ - t) ι)).a q = A.a q ⊔ scaled_sublattice N (φ - t) ι from rfl, shift_join_scaled_sublattice,
    show φ - t - -t = φ by ring]

variable (h : N.SublatticeShiftAndTailConditions)
include h

theorem exists_endomorphism_eventually_congruent (S : ℕ → r.N.toint_102.Sub ι) (hS : ∀ n, S n ∈ matrix_sublattice r h ι)
    (step : ∀ n, S n = S (n + 1) ⊔ exists_map_of_aeval_eq_zero_iff r (N.sublattice_at_level n ι)) : ∃ T ∈ imC r ι, ∀ n : ℕ, T ⊔ exists_map_of_aeval_eq_zero_iff r (N.sublattice_at_level n ι) = S n := by
  choose a ha e using hS
  have step_neg_eq_sublevel : ∀ n, a n = a (n + 1) ⊔ N.sublattice_at_level n ι := fun n => by
    have e' : exists_map_of_aeval_eq_zero_iff r (a n) = exists_map_of_aeval_eq_zero_iff r (a (n + 1) ⊔ N.sublattice_at_level n ι) := by rw [initial_term_sup, e, e, ← step]
    exact le_antisymm
      ((initial_term_le_iff r (measure_condition_of_bounded_sum h ((N.L ι).supClosed (ha _) (sublattice_at_level_mem _)))).1 e'.le)
      ((initial_term_le_iff r (measure_condition_of_bounded_sum h (ha n))).1 e'.ge)
  have tow : PowerDominatingFiltration (exists_valuation_adapted_coordinates N) a := ⟨antitone_nat_of_succ_le fun q => le_sup_left.trans (step_neg_eq_sublevel q).ge,
    fun q => (adapted_pow_eq_sublattice q).le.trans (le_sup_right.trans (step_neg_eq_sublevel q).ge)⟩
  let A : AntitoneMajorant N ι := .antitone_majorant_of_steps tow ha
  refine ⟨_, ⟨A, rfl⟩, fun n => ?_⟩
  rw [← scaled_sublattice_val, ← AntitoneMajorant.generator_bound_sup_initial, ← e]
  refine r.limit_eq_of_antitone_tail_eq (A.antitone_envelope _).projected_matrix_family_spec.anti antitone_const n fun q hq => ?_
  change a q ⊔ N.sublattice_at_level n ι = a n
  induction q, hq using Nat.le_induction with
  | base => exact sup_eq_left.2 ((adapted_pow_eq_sublattice n).ge.trans (tow.ge n))
  | succ q hq ih => rw [← ih, step_neg_eq_sublevel q, sup_assoc, sup_eq_right.2 (sublattice_at_level_antitone (Nat.cast_le.2 hq))]

def ofl_100 : Closed_1 where
  toCommensurableSublatticeFamily := norm r h
  C ι _ := imC r ι
  matrix_card_le ι _ := by
    rintro _ ⟨A, hA, rfl⟩
    exact ⟨.antitone_majorant_of_sequence (fun _ => ⟨A, hA⟩) antitone_const, AntitoneMajorant.majorant_value_eq_limit r _ _⟩
  bot_mem' ι _ := ⟨.box_parametrization_bot, AntitoneMajorant.projective_bound_bot r⟩
  matrix_mem_1 t _ := map_mem_image r t
  subspace_correspondence_inf_matrix t := by
    rintro _ ⟨A, rfl⟩ _ ⟨B, rfl⟩
    exact ⟨A.presentation_condition_combine B t, A.generator_inf_transform B r t⟩
  matrix_mem_closed S hS T hT := by
    classical
    rw [sum_index_submodule_eq_sup]
    exact (imC r _).supClosed (map_mem_image r _ hS) (map_mem_image r _ hT)
  exists_uniform_valuation_bound_of_is_algebraic t _ _ := exists_uniform_valuation_bound_of_is_algebraic r t
  iterate_mem_ratio_closure t ι _ := by
    rintro _ ⟨A, rfl⟩
    exact ⟨.antitone_majorant_of_sequence _ (A.shift_antitone (-t)), (AntitoneMajorant.majorant_value_eq_limit r _ _).trans (dual_threshold_eq_neg r t A).symm⟩
  matrix_family_identity t ι _ S := by
    obtain ⟨A, rfl⟩ := (finite_order_iso r h ι).surjective S
    exact (initial_term_neg_shift r t A).trans (initial_term_shift r h (-t) A rfl).symm
  ackermann_iterate_bound t ht ι _ := by
    rintro _ ⟨A, rfl⟩
    refine (dual_threshold_eq_neg r t A).trans_le (r.mono (A.shift_antitone _) A.projected_matrix_family_spec.anti fun q => ?_)
    have := h.chain t ht ι (N.shift (-t) ι (A.a q))
    rwa [← N.shift_add, add_neg_cancel, shift_zero_eq_value] at this
  shift_sup_initial t φ ι _ := by
    rintro _ ⟨A, rfl⟩
    exact (congrArg _ (scaled_power_eq_sup r φ)).trans ((shift_sup_initial r t φ A).trans (congrArg (fun X => exists_uniform_valuation_bound_of_is_algebraic r t (_ ⊔ X)) (scaled_power_eq_sup r _).symm))
  matrix_mem φ ι _ := by
    rintro _ ⟨A, rfl⟩
    obtain ⟨b, hb, e⟩ := A.exists_prime_rich_interval r (scaled_sublattice N φ ι)
    exact ⟨b, hb, e.trans (congrArg _ (scaled_power_eq_sup r φ).symm)⟩
  relative_measure_eq_of_le := by
    rintro ι _ _ ⟨A, rfl⟩ _ ⟨B, rfl⟩
    refine (A.rel_eq_isup_sup B r).trans (iSup_congr fun φ => ?_)
    rw [← scaled_power_eq_sup, ← r.N.rel_sup_right_1, ← sup_assoc]
    rfl
  limit S hS step := by
    obtain ⟨T, hT, e⟩ := exists_endomorphism_eventually_congruent r h S hS fun n => (step n).trans (congrArg _ (scaled_power_eq_sup r n))
    exact ⟨T, hT, fun n => (congrArg _ (scaled_power_eq_sup r n)).trans (e n)⟩
  tails := by
    rintro ι _ _ ⟨A, hA, rfl⟩
    refine (h.tails A hA).congr fun φ => ?_
    rw [← rel_initial_term_eq r A (measure_condition_of_bounded_sum h (sublattice_at_level_mem _)), ← rel_initial_term_eq r _ (measure_condition_of_bounded_sum h hA), ← scaled_power_eq_sup, ← scaled_power_eq_sup]
    rfl

end Ari_102.weighted_tuple_condition
