module

public import P.ExistsBoundedLocalIdealExpansion_M19127
public import P.TransformSubmoduleBot_M50951
import P.CompatibleSubobjectStepDecomposition_M49463

@[expose] public section

open MeasureTheory Filter Topology Polynomial
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace Ari_102.PrimeLocalAnalysis
open MetricCone Had_100 weighted_atlas_transform
variable {K : Type} [Field K] {M : Fin_101.{0} K}

def res_100 (f : M.toint_102.admissible_endomorphisms) : M.Sub Unit := int_102.Sub.transform_submodule f ⊤
def Stab (f : M.toint_102.admissible_endomorphisms) (S : M.Sub Unit) : Prop := S.transform_submodule f ≤ S
theorem eventually_bounded_unit_ratio (u : M.toint_102.admissible_endomorphismsˣ) {ι : Type} [Fintype ι] (S : M.Sub ι) :
    Fin_101.eta_100 (M := M) (S.transform_submodule u.1) = Fin_101.eta_100 S := by
  obtain ⟨φ, hφ, h⟩ := Fin_101.exists_measure_preserving_transform u
  rw [← h, hφ ι S]
theorem exists_transform_automorphism (u : M.toint_102.admissible_endomorphismsˣ) : ∃ φ : M.toint_102.Hom M.toint_102,
    ∀ (ι : Type) [Fintype ι] (S : M.Sub ι), φ.app ι S = S.transform_submodule u.1 := int_102.exists_measure_preserving_transform u
def unit_action_hom_1 (u : M.toint_102.admissible_endomorphismsˣ) : M.toint_102.Hom M.toint_102 := (exists_transform_automorphism u).choose
theorem transform_automorphism_apply (u : M.toint_102.admissible_endomorphismsˣ) (ι : Type) [Fintype ι] (S : M.Sub ι) : (unit_action_hom_1 u).app ι S = S.transform_submodule u.1 :=
  (exists_transform_automorphism u).choose_spec ι S
theorem unit_action_rank_measure (u : M.toint_102.admissible_endomorphismsˣ) (S : M.Sub Unit) : Fin_101.eta_100 (M := M) ((unit_action_hom_1 u).app Unit S) = Fin_101.eta_100 S := by
  rw [transform_automorphism_apply, eventually_bounded_unit_ratio]
def exists_generic_factorization (u : M.toint_102.admissible_endomorphismsˣ) (x : M.F) : M.F := Fin_101.map_mem_cone_of_maps_generators (unit_action_hom_1 u) (unit_action_rank_measure u) x
theorem step_transform (u : M.toint_102.admissible_endomorphismsˣ) (x : M.F) (a : ℝ) : (exists_generic_factorization u x).step a = (x.step a).transform_submodule u.1 :=
  transform_automorphism_apply u Unit _
theorem unit_action_mul (u u' : M.toint_102.admissible_endomorphismsˣ) (x : M.F) : exists_generic_factorization (u * u') x = exists_generic_factorization u (exists_generic_factorization u' x) :=
  Mri_100.ext (funext fun a => by simp only [step_transform, Units.val_mul, int_102.Sub.transform_submodule_mul])
theorem generic_factorization_add (u : M.toint_102.admissible_endomorphismsˣ) (x y : M.F) : exists_generic_factorization u (x ⊞₂ y) = exists_generic_factorization u x ⊞₂ exists_generic_factorization u y := Fin_101.map_binary_sum _ _ x y
theorem factorization_smul (u : M.toint_102.admissible_endomorphismsˣ) (c : ℝ≥0) (x : M.F) : exists_generic_factorization u (c • x) = c • exists_generic_factorization u x := Fin_101.map_cone_smul _ _ c x
theorem factorization_preserves_bilinear_form (u : M.toint_102.admissible_endomorphismsˣ) (x y : M.F) : matrix_family_bilinear_form (exists_generic_factorization u x) (exists_generic_factorization u y) = matrix_family_bilinear_form x y := Fin_101.pairing_map_map _ _ x y
theorem fixed_of_stabilizes_steps {u : M.toint_102.admissible_endomorphismsˣ} {x : M.F} (h : ∀ a, Stab u.1 (x.step a)) : exists_generic_factorization u x = x :=
  Mri_100.ext (funext fun a => (step_transform u x a).trans (Fin_101.eq_of_le_of_rank_ge (h a) (eventually_bounded_unit_ratio u _).ge))

section Calculus
variable {e f g : M.toint_102.admissible_endomorphisms} {S : M.Sub Unit}
theorem im_real_matrix_mul (f g : M.toint_102.admissible_endomorphisms) : res_100 (f * g) = (res_100 g).transform_submodule f := int_102.Sub.transform_submodule_mul f g ⊤
theorem restriction_mul_le_left (f g : M.toint_102.admissible_endomorphisms) : res_100 (f * g) ≤ res_100 f := int_102.Sub.transform_mul_le_transform f g
theorem lie_restriction_add_le_sup (f g : M.toint_102.admissible_endomorphisms) : res_100 (f + g) ≤ res_100 f ⊔ res_100 g := int_102.Sub.transform_add_le_sup f g ⊤
theorem support_eq_bot_iff_1 : res_100 f = ⊥ ↔ f = 0 := int_102.Sub.transform_top_eq_bot_iff
theorem support_le_iff_idempotent_mul_eq (he : e * e = e) : res_100 f ≤ res_100 e ↔ e * f = f := int_102.Sub.mem_projector_image_iff_fixed he
theorem transform_le_restriction (f : M.toint_102.admissible_endomorphisms) (S : M.Sub Unit) : S.transform_submodule f ≤ res_100 f := int_102.Sub.transform_submodule_mono f le_top
theorem neg_lt_multiplier_im (f : M.toint_102.admissible_endomorphisms) : Fin_101.eta_100 (res_100 f) = Fin_101.exi_111 f := rfl

theorem Stab.exists_bounded_local_ideal_expansion (S : M.Sub Unit) : Stab 0 S := (int_102.Sub.transform_zero S).trans_le bot_le
theorem Stab.tendsto_of_flat_valuation_transfer (S : M.Sub Unit) : Stab 1 S := (int_102.Sub.transform_submodule_one S).le
theorem Stab.mul (hf : Stab f S) (hg : Stab g S) : Stab (f * g) S :=
  (int_102.Sub.transform_submodule_mul f g S).trans_le ((int_102.Sub.transform_submodule_mono f hg).trans hf)
theorem Stab.add (hf : Stab f S) (hg : Stab g S) : Stab (f + g) S := (int_102.Sub.transform_add_le_sup f g S).trans (sup_le hf hg)
theorem Stab.fg_adjoin_and_is_transcendence_basis (hf : Stab f S) (hg : Stab g S) : Stab (f - g) S := (int_102.Sub.transform_le_of_singletons f g S).trans (sup_le hf hg)
theorem Stab.smul (c : K) (hf : Stab f S) : Stab (c • f) S := (int_102.Sub.transform_smul_le c f S).trans hf
theorem Stab.pol_100 {J : Type*} {s : Finset J} {a : J → M.toint_102.admissible_endomorphisms} (h : ∀ j ∈ s, Stab (a j) S) :
    Stab (∑ j ∈ s, a j) S := int_102.Sub.transform_sum_le h

theorem eq_zero_of_eventual_rank_bound {α : Type*} {l : Filter α} [l.NeBot] {r : α → ℝ} (hr : Tendsto r l (𝓝 0))
    (h : ∀ᶠ n in l, Fin_101.exi_111 f ≤ r n) : f = 0 :=
  Fin_101.minor_rank_eq_zero_iff.1 (le_antisymm (ge_of_tendsto hr h) (Fin_101.rel_100 f))
end Calculus

structure SquareSummableGrading (M : Fin_101.{0} K) where
  π : ℤ → M.toint_102.admissible_endomorphisms
  idem : ∀ i, π i * π i = π i
  ske_100 : ∀ i j, i ≠ j → π i * π j = 0
  total : ⨆ i, res_100 (π i) = ⊤
  sq : Summable fun i : ℤ => (i : ℝ) ^ 2 * Fin_101.eta_100 (res_100 (π i))
namespace SquareSummableGrading
variable (G : SquareSummableGrading M)
def finrank_le_sum_local_contributions (i : ℤ) : M.Sub Unit := ⨆ l ≥ i, res_100 (G.π l)
def weight_lt_of_boundary_bound (i : ℤ) : M.Sub Unit := ⨆ l < i, res_100 (G.π l)
def DifferentialComparisonFamily (n : ℕ) : Prop := ∀ i : ℤ, i < -n ∨ n ≤ i → G.π i = 0

theorem graded_projection_mul (i j : ℤ) : G.π i * G.π j = if i = j then G.π i else 0 := by
  split_ifs with h
  exacts [h ▸ G.idem i, G.ske_100 i j h]

theorem weighted_projection_sum_mul (a : ℤ → M.toint_102.admissible_endomorphisms) {s : Finset ℤ} {i : ℤ} (hi : i ∈ s) :
    (∑ j ∈ s, a j * G.π j) * G.π i = a i * G.π i := by
  rw [Finset.sum_mul, Finset.sum_eq_single_of_mem i hi fun j _ h => by rw [mul_assoc, G.ske_100 j i h, mul_zero],
    mul_assoc, G.idem]

theorem sum_projections_mul_projection {s : Finset ℤ} {i : ℤ} (hi : i ∈ s) : (∑ j ∈ s, G.π j) * G.π i = G.π i := by
  simpa using G.weighted_projection_sum_mul 1 hi

theorem projection_sum_mul_of_subset {s t : Finset ℤ} (h : s ⊆ t) : (∑ j ∈ t, G.π j) * ∑ j ∈ s, G.π j = ∑ j ∈ s, G.π j := by
  rw [Finset.mul_sum]
  exact Finset.sum_congr rfl fun i hi => G.sum_projections_mul_projection (h hi)

theorem tendsto_projection_remainder : Tendsto (fun s : Finset ℤ => Fin_101.exi_111 (1 - ∑ i ∈ s, G.π i)) atTop (𝓝 0) := by
  have idem : ∀ s : Finset ℤ, (∑ j ∈ s, G.π j) * ∑ j ∈ s, G.π j = ∑ j ∈ s, G.π j := fun s =>
    G.projection_sum_mul_of_subset subset_rfl
  have mono : Monotone fun s : Finset ℤ => res_100 (∑ i ∈ s, G.π i) := fun s t h =>
    (support_le_iff_idempotent_mul_eq (idem t)).2 (G.projection_sum_mul_of_subset h)
  have top : ⨆ s : Finset ℤ, res_100 (∑ i ∈ s, G.π i) = ⊤ :=
    top_le_iff.1 (G.total.ge.trans (iSup_le fun i => le_iSup_of_le {i} (by rw [Finset.sum_singleton])))
  have lim := (CompleteValuedLattice.tendsto_val_isup_of_monotone mono).const_sub M.paired_integrals_eq_diagonal
  rw [top, Fin_101.val_eq_ratio_multiplier, ← Fin_101.paired_integrals_eq_diagonal, sub_self] at lim
  exact lim.congr fun s => sub_eq_of_eq_add' (Fin_101.add_of_is_compl (int_102.Sub.idempotent_images_complementary (idem s))).symm

theorem summable_restricted_projections : Summable fun i : ℤ => Fin_101.eta_100 (res_100 (G.π i)) := by
  refine G.sq.of_norm_bounded_eventually ((eventually_cofinite_ne 0).mono fun i hi => ?_)
  rw [Real.norm_of_nonneg (Fin_101.subspace_measure_nonneg_1 _)]
  exact le_mul_of_one_le_left (Fin_101.subspace_measure_nonneg_1 _) (by exact_mod_cast (one_le_sq_iff_one_le_abs i).2 (Int.one_le_abs hi))

theorem summable_weighted_projection_rank (t : ℝ) : Summable fun i : ℤ => (i + t) ^ 2 * Fin_101.eta_100 (res_100 (G.π i)) := by
  refine ((G.sq.mul_left 2).add (G.summable_restricted_projections.mul_left (2 * t ^ 2))).of_nonneg_of_le
    (fun i => mul_nonneg (sq_nonneg _) (Fin_101.subspace_measure_nonneg_1 _)) fun i => ?_
  rw [← mul_assoc, ← add_mul]
  exact mul_le_mul_of_nonneg_right (by nlinarith [sq_nonneg (i - t)]) (Fin_101.subspace_measure_nonneg_1 _)

theorem restrict_eq_iSup_projections (f : M.toint_102.admissible_endomorphisms) : res_100 f = ⨆ i, res_100 (f * G.π i) := by
  simp only [im_real_matrix_mul, ← Fin_101.transform_i_sup, G.total]
  rfl

theorem ext_of_mul_proj_eq {f g : M.toint_102.admissible_endomorphisms} (h : ∀ i, f * G.π i = g * G.π i) : f = g := by
  rw [← sub_eq_zero, ← support_eq_bot_iff_1, G.restrict_eq_iSup_projections]
  exact iSup_eq_bot.2 fun i => by rw [sub_mul, h, sub_self, support_eq_bot_iff_1]

theorem ext_of_projections {f g : M.toint_102.admissible_endomorphisms} (h : ∀ i, G.π i * f = G.π i * g) : f = g := by
  refine sub_eq_zero.1 (eq_zero_of_eventual_rank_bound G.tendsto_projection_remainder (.of_forall fun s => ?_))
  have : (1 - ∑ i ∈ s, G.π i) * (f - g) = f - g := by simp [sub_mul, mul_sub, Finset.sum_mul, h]
  exact this ▸ (Fin_101.rank_mul_le_both _ _).1

theorem exi_105 (a : ℤ → M.toint_102.admissible_endomorphisms) : ∃ u : M.toint_102.admissible_endomorphisms, ∀ i, u * G.π i = a i * G.π i := by
  obtain ⟨u, hu⟩ := Fin_101.exi_132 (fun i => a i * G.π i)
    (G.summable_restricted_projections.of_nonneg_of_le (fun _ => Fin_101.rel_100 _) fun i => (Fin_101.rank_mul_le_both _ _).2)
  refine ⟨u, fun i => (sub_eq_zero.1 (eq_zero_of_eventual_rank_bound hu ((eventually_ge_atTop {i}).mono fun s hi => ?_))).symm⟩
  rw [← G.weighted_projection_sum_mul a (Finset.singleton_subset_iff.1 hi), ← sub_mul]
  exact (Fin_101.rank_mul_le_both _ _).1

def fif_100 (f : ℤ → K) : M.toint_102.admissible_endomorphisms := (G.exi_105 fun i => f i • 1).choose
theorem spectral_sum_mul_projection (f : ℤ → K) (i : ℤ) : G.fif_100 f * G.π i = f i • G.π i := by
  rw [fif_100, (G.exi_105 fun i => f i • 1).choose_spec i, smul_one_mul]
theorem projection_mul_spectral_sum (f : ℤ → K) (i : ℤ) : G.π i * G.fif_100 f = f i • G.π i := G.ext_of_mul_proj_eq fun j => by
  rw [mul_assoc, spectral_sum_mul_projection, mul_smul_comm, smul_mul_assoc, graded_projection_mul]
  split_ifs with h
  exacts [by rw [h], by simp]
theorem map_pointwise_mul (f g : ℤ → K) : G.fif_100 (f * g) = G.fif_100 f * G.fif_100 g := G.ext_of_mul_proj_eq fun i => by
  rw [mul_assoc, spectral_sum_mul_projection, spectral_sum_mul_projection, mul_smul_comm, spectral_sum_mul_projection, smul_smul, Pi.mul_apply, mul_comm]
theorem family_bound_add_2 (f g : ℤ → K) : G.fif_100 (f + g) = G.fif_100 f + G.fif_100 g := G.ext_of_mul_proj_eq fun i => by
  rw [add_mul, spectral_sum_mul_projection, spectral_sum_mul_projection, spectral_sum_mul_projection, Pi.add_apply, add_smul]
theorem family_map_smul (c : K) (f : ℤ → K) : G.fif_100 (c • f) = c • G.fif_100 f := G.ext_of_mul_proj_eq fun i => by
  rw [smul_mul_assoc, spectral_sum_mul_projection, spectral_sum_mul_projection, smul_smul, Pi.smul_apply, smul_eq_mul]
theorem finite_family_bound_one : G.fif_100 1 = 1 := G.ext_of_mul_proj_eq fun i => by rw [spectral_sum_mul_projection, Pi.one_apply, one_smul, one_mul]

theorem stable_of_stable_blocks_1 {f : M.toint_102.admissible_endomorphisms} {S : M.Sub Unit} (h : ∀ i j, Stab (G.π i * f * G.π j) S) :
    Stab f S := by
  let e := fun s : Finset ℤ => ∑ i ∈ s, G.π i
  refine Fin_101.le_of_eventually_le_sup_vanishing (l := atTop) (T := fun s => res_100 ((1 - e s) * f + e s * f * (1 - e s))) ?_
    (.of_forall fun s => ?_)
  · refine squeeze_zero (fun _ => Fin_101.subspace_measure_nonneg_1 _) (fun s => ?_)
      (by simpa using G.tendsto_projection_remainder.add G.tendsto_projection_remainder)
    exact (Fin_101.rank_add_le_of_sup_le _ _).trans (add_le_add (Fin_101.rank_mul_le_both _ _).1 (Fin_101.rank_mul_le_both _ _).2)
  · have block : Stab (e s * f * e s) S := by
      simp only [e, Finset.sum_mul, Finset.mul_sum]
      exact Stab.pol_100 fun j _ => Stab.pol_100 fun i _ => h i j
    have split : f = e s * f * e s + ((1 - e s) * f + e s * f * (1 - e s)) := by noncomm_ring
    conv_lhs => rw [split]
    exact (int_102.Sub.transform_add_le_sup _ _ S).trans (sup_le_sup block (transform_le_restriction _ S))

theorem stable_of_stable_blocks {f : M.toint_102.admissible_endomorphisms} {S : M.Sub Unit} (h : ∀ i j, Stab (G.π i * f * G.π j) S)
    (h_arg_9023 : ∀ i, Stab (G.π i) S) : Stab f S := G.stable_of_stable_blocks_1 h

theorem sta_104 {S : M.Sub Unit} (hS : ∀ i, Stab (G.π i) S) (f : ℤ → K) : Stab (G.fif_100 f) S :=
  G.stable_of_stable_blocks_1 fun i j => by rw [projection_mul_spectral_sum]; exact ((hS i).smul _).mul (hS j)

def thi_100 (s : Set ℤ) : M.toint_102.admissible_endomorphisms := G.fif_100 (s.indicator 1)

open Classical in
theorem projection_sum_mul_projection (s : Set ℤ) (i : ℤ) : G.thi_100 s * G.π i = if i ∈ s then G.π i else 0 := by
  rw [thi_100, spectral_sum_mul_projection, Set.indicator_apply]
  split_ifs <;> simp

theorem frame_matrix_mul (s t : Set ℤ) : G.thi_100 s * G.thi_100 t = G.thi_100 (s ∩ t) := by rw [thi_100, thi_100, thi_100, ← map_pointwise_mul, Set.inter_indicator_one]
theorem frame_matrix_idempotent (s : Set ℤ) : G.thi_100 s * G.thi_100 s = G.thi_100 s := by rw [frame_matrix_mul, Set.inter_self]
theorem one_sub_frame_eq_compl (s : Set ℤ) : 1 - G.thi_100 s = G.thi_100 sᶜ := by
  rw [sub_eq_iff_eq_add, thi_100, thi_100, ← family_bound_add_2, Set.indicator_compl_add_self, finite_family_bound_one]
theorem frame_matrix_singleton (i : ℤ) : G.thi_100 {i} = G.π i := G.ext_of_mul_proj_eq fun j => by
  rw [projection_sum_mul_projection, graded_projection_mul]
  by_cases h : i = j <;> simp [h, eq_comm]
theorem tail_projection_sub_successor (i : ℤ) : G.thi_100 (Set.Ici i) - G.thi_100 (Set.Ici (i + 1)) = G.π i := by
  rw [← G.frame_matrix_singleton, sub_eq_iff_eq_add, thi_100, thi_100, thi_100, ← family_bound_add_2, ← Set.Ioi_insert, Set.insert_eq,
    Set.indicator_union_of_disjoint (by simp)]
  rfl

theorem transform_projection_eq_supremum (f : M.toint_102.admissible_endomorphisms) (s : Set ℤ) : (res_100 (G.thi_100 s)).transform_submodule f = ⨆ l ∈ s, res_100 (f * G.π l) := by
  rw [← im_real_matrix_mul, G.restrict_eq_iSup_projections]
  refine iSup_congr fun l => ?_
  rw [mul_assoc, projection_sum_mul_projection]
  split_ifs with h <;> simp [h, support_eq_bot_iff_1]

theorem dis_114 (s : Set ℤ) : res_100 (G.thi_100 s) = ⨆ l ∈ s, res_100 (G.π l) := by
  simpa only [int_102.Sub.transform_submodule_one, one_mul] using G.transform_projection_eq_supremum 1 s
theorem local_contribution_eq_tail_norm (i : ℤ) : G.finrank_le_sum_local_contributions i = res_100 (G.thi_100 (Set.Ici i)) := (G.dis_114 _).symm
theorem symmetric_theta_factorization (i : ℤ) : G.weight_lt_of_boundary_bound i = res_100 (G.thi_100 (Set.Iio i)) := (G.dis_114 _).symm
theorem local_rank_antitone : Antitone G.finrank_le_sum_local_contributions := fun _ _ h => biSup_mono fun _ hl => h.trans hl
theorem boundary_weight_monotone : Monotone G.weight_lt_of_boundary_bound := fun _ _ h => biSup_mono fun _ hl => hl.trans_le h
theorem restrict_representation_le {i l : ℤ} (h : i ≤ l) : res_100 (G.π l) ≤ G.finrank_le_sum_local_contributions i := le_iSup₂_of_le l h le_rfl
theorem representation_le_weight_of_lt {i l : ℤ} (h : l < i) : res_100 (G.π l) ≤ G.weight_lt_of_boundary_bound i := le_iSup₂_of_le l h le_rfl

theorem is_compl_step_of_mass_zero (i : ℤ) : IsCompl (G.finrank_le_sum_local_contributions i) (G.weight_lt_of_boundary_bound i) := by
  rw [local_contribution_eq_tail_norm, symmetric_theta_factorization, ← Set.compl_Ici, ← one_sub_frame_eq_compl]
  exact int_102.Sub.idempotent_images_complementary (G.frame_matrix_idempotent _)

theorem transform_tail_eq_supremum (f : M.toint_102.admissible_endomorphisms) (i : ℤ) : (G.finrank_le_sum_local_contributions i).transform_submodule f = ⨆ l ≥ i, res_100 (f * G.π l) := by
  rw [local_contribution_eq_tail_norm, transform_projection_eq_supremum]
  rfl
theorem transform_eq_sup_projections (f : M.toint_102.admissible_endomorphisms) (i : ℤ) : (G.weight_lt_of_boundary_bound i).transform_submodule f = ⨆ l < i, res_100 (f * G.π l) := by
  rw [symmetric_theta_factorization, transform_projection_eq_supremum]
  rfl

theorem subspace_eq_sup_complementary_intersections (S : M.Sub Unit) : (∀ i, Stab (G.π i) S) ↔ ∀ i, S = S ⊓ G.finrank_le_sum_local_contributions i ⊔ S ⊓ G.weight_lt_of_boundary_bound i := by
  have cut : ∀ i, Stab (G.thi_100 (Set.Ici i)) S ↔ S = S ⊓ G.finrank_le_sum_local_contributions i ⊔ S ⊓ G.weight_lt_of_boundary_bound i := fun i => by
    rw [local_contribution_eq_tail_norm, symmetric_theta_factorization, ← Set.compl_Ici, ← one_sub_frame_eq_compl]
    exact int_102.invariant_iff_inf_sup_complement (G.frame_matrix_idempotent _) S
  simp only [← cut]
  exact ⟨fun h i => G.sta_104 h _, fun h i => G.tail_projection_sub_successor i ▸ (h i).fg_adjoin_and_is_transcendence_basis (h (i + 1))⟩

def aeval_map_subring : SquareSummableGrading M where
  π i := G.π (-i - 1)
  idem _ := G.idem _
  ske_100 i j h := G.ske_100 _ _ (by omega)
  total := top_le_iff.1 (G.total.ge.trans (iSup_le fun i => le_iSup_of_le (-i - 1) (by simp)))
  sq := by
    have inj : Function.Injective fun i : ℤ => -i - 1 := fun i j (h : -i - 1 = -j - 1) => by omega
    simpa [Function.comp_def] using (G.summable_weighted_projection_rank 1).comp_injective inj

theorem dual_tail_eq_negative_weight (i : ℤ) : G.aeval_map_subring.finrank_le_sum_local_contributions i = G.weight_lt_of_boundary_bound (-i) :=
  le_antisymm (iSup₂_le fun l hl => G.representation_le_weight_of_lt (by omega))
    (iSup₂_le fun l hl => le_iSup₂_of_le (-l - 1) (by omega) (by simp [aeval_map_subring]))

theorem frame_rank_eq_sum (s : Set ℤ) : Fin_101.eta_100 (res_100 (G.thi_100 s)) ≤ ∑' l, s.indicator (fun l => Fin_101.eta_100 (res_100 (G.π l))) l := by
  have val : ∀ l, val (⨆ _ : l ∈ s, res_100 (G.π l)) = s.indicator (fun l => Fin_101.eta_100 (res_100 (G.π l))) l := fun l => by
    by_cases h : l ∈ s <;> simp [h, Fin_101.val_eq_ratio_multiplier, Fin_101.bottom_weight_eq_zero]
  rw [dis_114, ← Fin_101.val_eq_ratio_multiplier, ← tsum_congr val]
  exact CompleteValuedLattice.valuation_sup_le_tsum ((G.summable_restricted_projections.indicator s).congr fun l => (val l).symm)

theorem tendsto_mul_tail_rank_zero : Tendsto (fun n : ℕ => (n : ℝ) * Fin_101.eta_100 (G.finrank_le_sum_local_contributions n)) atTop (𝓝 0) := by
  let c := fun l => Fin_101.eta_100 (res_100 (G.π l))
  have lim : Tendsto (fun n : ℕ => ∑' l, n * (Set.Ici (n : ℤ)).indicator c l) atTop (𝓝 (∑' _ : ℤ, (0 : ℝ))) := by
    refine tendsto_tsum_of_dominated_convergence G.sq (fun l => tendsto_const_nhds.congr' ?_)
      (.of_forall fun n l => ?_)
    · filter_upwards [eventually_gt_atTop l.toNat] with n hn
      rw [Set.indicator_of_notMem (by simp only [Set.mem_Ici]; omega), mul_zero]
    · by_cases h : l ∈ Set.Ici (n : ℤ)
      · rw [Set.indicator_of_mem h, Real.norm_of_nonneg (mul_nonneg n.cast_nonneg (Fin_101.subspace_measure_nonneg_1 _))]
        exact mul_le_mul_of_nonneg_right (by exact_mod_cast h.trans (Int.le_self_sq l)) (Fin_101.subspace_measure_nonneg_1 _)
      · rw [Set.indicator_of_notMem h, mul_zero, norm_zero]
        exact mul_nonneg (sq_nonneg _) (Fin_101.subspace_measure_nonneg_1 _)
  rw [tsum_zero] at lim
  refine squeeze_zero (fun n => mul_nonneg n.cast_nonneg (Fin_101.subspace_measure_nonneg_1 _)) (fun n => ?_) lim
  rw [tsum_mul_left, local_contribution_eq_tail_norm]
  exact mul_le_mul_of_nonneg_left (G.frame_rank_eq_sum _) n.cast_nonneg

theorem sup_local_contributions_eq_top : ⨆ i, G.finrank_le_sum_local_contributions i = ⊤ :=
  top_le_iff.1 (G.total.ge.trans (iSup_mono fun _ => G.restrict_representation_le le_rfl))

theorem local_submodules_intersection_eq_bot : ⨅ i, G.finrank_le_sum_local_contributions i = ⊥ := by
  refine CompleteValuedLattice.eq_bot_of_val_nonpos_1 (ge_of_tendsto G.tendsto_mul_tail_rank_zero ((eventually_ge_atTop 1).mono fun n hn => ?_))
  exact (Fin_101.ratio_multiplier_mono (iInf_le _ _)).trans (le_mul_of_one_le_left (Fin_101.subspace_measure_nonneg_1 _) (by exact_mod_cast hn))

private theorem integrable_on_positive_tail_rank : IntegrableOn (fun a : ℝ => a * Fin_101.eta_100 (G.finrank_le_sum_local_contributions ⌈a - 1 / 2⌉)) (Set.Ioi 0) := by
  refine antitone_indicator_sum_bound (fun l => Fin_101.subspace_measure_nonneg_1 (res_100 (G.π l))) (G.summable_weighted_projection_rank (1 / 2))
    (fun a b h => Fin_101.ratio_multiplier_mono (G.local_rank_antitone (Int.ceil_mono (by linarith)))) (fun _ => Fin_101.subspace_measure_nonneg_1 _) fun a _ => ?_
  rw [local_contribution_eq_tail_norm]
  refine (ENNReal.ofReal_le_ofReal (G.frame_rank_eq_sum _)).trans (le_of_eq ?_)
  rw [ENNReal.ofReal_tsum_of_nonneg (fun _ => Set.indicator_nonneg (fun _ _ => Fin_101.subspace_measure_nonneg_1 _) _)
    (G.summable_restricted_projections.indicator _)]
  refine tsum_congr fun l => ?_
  simp only [Set.indicator_apply, Set.mem_Ici, Set.mem_Iic, Int.ceil_le, sub_le_iff_le_add]
  split_ifs <;> simp

theorem complete_rounded_filtration : IsCompleteFiltration fun a : ℝ => G.finrank_le_sum_local_contributions ⌈a - 1 / 2⌉ where
  anti a b h := G.local_rank_antitone (Int.ceil_mono (by linarith))
  left a := by
    refine le_antisymm (le_iInf₂ fun b hb => G.local_rank_antitone (Int.ceil_mono (by linarith [hb.le]))) ?_
    obtain ⟨b, h₁, h₂⟩ := exists_between
      (show (⌈a - 1 / 2⌉ : ℝ) - 1 / 2 < a by linarith [Int.ceil_lt_add_one (a - 1 / 2)])
    exact iInf₂_le_of_le b h₂ (G.local_rank_antitone (Int.le_ceil_iff.2 (by linarith)))
  top := top_le_iff.1 (G.sup_local_contributions_eq_top.ge.trans (iSup_le fun i => le_iSup_of_le (i + 1 / 2) (by simp)))
  bot := le_bot_iff.1 ((le_iInf fun i => iInf_le_of_le ((i : ℤ) + 1 / 2 : ℝ) (by simp)).trans G.local_submodules_intersection_eq_bot.le)
  integrable_of_antitone := G.integrable_on_positive_tail_rank
  integral_difference_integrable := by
    have rev : IntegrableOn (fun a : ℝ => -a * Fin_101.eta_100 (G.aeval_map_subring.finrank_le_sum_local_contributions ⌈-a - 1 / 2⌉)) (Set.Iio 0) :=
      IntegrableOn.comp_neg_Iio (f := fun a : ℝ => a * Fin_101.eta_100 (G.aeval_map_subring.finrank_le_sum_local_contributions ⌈a - 1 / 2⌉))
        (by rw [neg_zero]; exact G.aeval_map_subring.integrable_on_positive_tail_rank)
    have anti : Antitone fun a : ℝ => val (G.finrank_le_sum_local_contributions ⌈a - 1 / 2⌉) := fun a b h =>
      Fin_101.ratio_multiplier_mono (G.local_rank_antitone (Int.ceil_mono (by linarith)))
    refine rev.mono' (measurable_id.mul (measurable_const.sub anti.measurable)).aestronglyMeasurable
      (ae_restrict_of_forall_mem measurableSet_Iio fun a ha => ?_)
    rw [Fin_101.weight_integral_eq_double_sum, Fin_101.val_eq_ratio_multiplier, sub_eq_of_eq_add' (Fin_101.add_of_is_compl (G.is_compl_step_of_mass_zero _)).symm, norm_mul,
      Real.norm_of_nonpos ha.le, Real.norm_of_nonneg (Fin_101.subspace_measure_nonneg_1 _), dual_tail_eq_negative_weight]
    refine mul_le_mul_of_nonneg_left (Fin_101.ratio_multiplier_mono (G.boundary_weight_monotone ?_)) (neg_nonneg.2 ha.le)
    rw [le_neg, Int.ceil_le]
    push_cast
    linarith [Int.ceil_lt_add_one (a - 1 / 2)]

theorem complete_half_integer_filtration : IsCompleteFiltration fun a : ℝ => G.weight_lt_of_boundary_bound (-⌈a - 1 / 2⌉) := by simpa only [dual_tail_eq_negative_weight] using G.aeval_map_subring.complete_rounded_filtration
def coordinate_weight : M.F := G.complete_rounded_filtration.adjoint_sub_eq_smul_imaginary_unit
def w' : M.F := G.complete_half_integer_filtration.adjoint_sub_eq_smul_imaginary_unit
theorem coordinate_weight_step_eq_ceil (a : ℝ) : G.coordinate_weight.step a = G.finrank_le_sum_local_contributions ⌈a - 1 / 2⌉ := rfl
theorem step_eq_weight_neg_ceil (a : ℝ) : G.w'.step a = G.weight_lt_of_boundary_bound (-⌈a - 1 / 2⌉) := rfl

theorem paired_weights_add_eq_zero : Mri_100.compatible_ring_filtrations G.coordinate_weight G.w' := by
  refine Mri_100.compatible_of_dense_complements ((Set.countable_range fun i : ℤ => (i : ℝ) + 1 / 2).dense_compl ℝ) fun a ha => ?_
  have ne : a - 1 / 2 ≠ ⌈a - 1 / 2⌉ := fun h => ha ⟨_, eq_add_of_sub_eq h |>.symm⟩
  have : ⌈-a - 1 / 2⌉ = -⌈a - 1 / 2⌉ := by
    rw [Int.ceil_eq_iff]
    push_cast
    constructor <;> linarith [(Int.le_ceil (a - 1 / 2)).lt_of_ne ne, Int.ceil_lt_add_one (a - 1 / 2)]
  rw [coordinate_weight_step_eq_ceil, step_eq_weight_neg_ceil, this, neg_neg]
  exact G.is_compl_step_of_mass_zero _

theorem com_101 (S : M.Sub Unit) : Mri_100.filtration_pair_compatible_1 G.coordinate_weight G.w' S ↔ ∀ i, Stab (G.π i) S := by
  rw [subspace_eq_sup_complementary_intersections]
  constructor
  · intro h i
    refine le_antisymm ((G.paired_weights_add_eq_zero.compatible_subobject_step_decomposition h (i + 1 / 2)).trans_le ?_) (sup_le inf_le_left inf_le_left)
    rw [coordinate_weight_step_eq_ceil, add_sub_cancel_right, Int.ceil_intCast]
    refine sup_le_sup_left (inf_le_inf_left S (iSup₂_le fun b hb => G.boundary_weight_monotone ?_)) _
    rw [neg_le, Int.le_ceil_iff]
    push_cast
    linarith [Set.mem_Ioi.1 hb]
  · refine fun h => (G.paired_weights_add_eq_zero.com_101 S).2 fun a _ => ?_
    refine le_antisymm ((h ⌈a - 1 / 2⌉).trans_le ?_) (sup_le inf_le_left inf_le_left)
    refine sup_le_sup_left (inf_le_inf_left S (G.boundary_weight_monotone ?_)) _
    rw [le_neg, Int.ceil_le]
    push_cast
    linarith [Int.ceil_lt_add_one (a - 1 / 2)]

theorem DifferentialComparisonFamily.upper_step_eq_bot_of_ge {G : SquareSummableGrading M} {n : ℕ} (h : G.DifferentialComparisonFamily n) {i : ℤ} (hi : n ≤ i) : G.finrank_le_sum_local_contributions i = ⊥ :=
  le_bot_iff.1 (iSup₂_le fun l hl => (support_eq_bot_iff_1.2 (h l (.inr (hi.trans hl)))).le)
theorem DifferentialComparisonFamily.lower_step_eq_bot_of_le_neg {G : SquareSummableGrading M} {n : ℕ} (h : G.DifferentialComparisonFamily n) {i : ℤ} (hi : i ≤ -n) : G.weight_lt_of_boundary_bound i = ⊥ :=
  le_bot_iff.1 (iSup₂_le fun l hl => (support_eq_bot_iff_1.2 (h l (.inl (hl.trans_le hi)))).le)
theorem DifferentialComparisonFamily.upper_step_eq_top_of_le_neg {G : SquareSummableGrading M} {n : ℕ} (h : G.DifferentialComparisonFamily n) {i : ℤ} (hi : i ≤ -n) : G.finrank_le_sum_local_contributions i = ⊤ := by
  rw [← (G.is_compl_step_of_mass_zero i).sup_eq_top, h.lower_step_eq_bot_of_le_neg hi, sup_bot_eq]

theorem DifferentialComparisonFamily.integral_filtration_double_weight {G : SquareSummableGrading M} {n : ℕ} (h : G.DifferentialComparisonFamily n) (m : ℕ) : is_bounded_integral_filtration (((2 * m : ℕ) : ℝ≥0) • G.coordinate_weight) (2 * m * n) := by
  rcases m.eq_zero_or_pos with rfl | hm
  · simpa using is_bounded_integral_filtration.exists_bounded_local_ideal_expansion
  have pos : (0 : ℝ) < 2 * m := by positivity
  have step : ∀ a, (((2 * m : ℕ) : ℝ≥0) • G.coordinate_weight).step a = G.finrank_le_sum_local_contributions ⌈a / (2 * m) - 1 / 2⌉ := fun a => by
    rw [Mri_100.smul_step_bounds (by positivity), coordinate_weight_step_eq_ceil]
    simp
  have ceil : ∀ (a : ℝ) (k : ℤ), ⌈a / (2 * m) - 1 / 2⌉ ≤ k ↔ a ≤ (2 * m * k + m : ℤ) := fun a k => by
    rw [Int.ceil_le, sub_le_iff_le_add, div_le_iff₀ pos]
    exact iff_of_eq (by push_cast; ring_nf)
  simp only [is_bounded_integral_filtration, step]
  refine ⟨fun a => congrArg G.finrank_le_sum_local_contributions (eq_of_forall_ge_iff fun k => ?_), h.upper_step_eq_top_of_le_neg ?_, h.upper_step_eq_bot_of_ge ?_⟩
  · rw [ceil, ceil, ← Int.ceil_le, Int.cast_le]
  · rw [ceil]
    push_cast
    linarith
  · rw [← Int.sub_one_lt_iff, ← not_le, ceil, not_le]
    push_cast
    linarith

section Chain
variable {A : Type*} [Ring A] {e : ℤ → A} (mul : ∀ i j, e i * e j = e (max i j))
include mul
private theorem mul_idempotent_diff (i l : ℤ) : e i * (e l - e (l + 1)) = if i ≤ l then e l - e (l + 1) else 0 := by
  rw [mul_sub, mul, mul]
  split_ifs with hl
  · rw [max_eq_right hl, max_eq_right (by omega)]
  · rw [max_eq_left (by omega), max_eq_left (by omega), sub_self]

private theorem projection_difference_mul (i j : ℤ) :
    (e i - e (i + 1)) * (e j - e (j + 1)) = if i = j then e j - e (j + 1) else 0 := by
  rw [sub_mul, mul_idempotent_diff mul, mul_idempotent_diff mul]
  split_ifs <;> first | omega | simp

private theorem successive_difference_mul_eq_zero (i : ℤ) : (e i - e (i + 1)) * e (i + 1) = 0 := by simp [sub_mul, mul]
end Chain

private theorem exists_bounded_matrix_chain {A C : ℤ → M.Sub Unit} (hA : Antitone A) (hC : Monotone C)
    (h : ∀ i, IsCompl (A i) (C i)) : ∃ e : ℤ → M.toint_102.admissible_endomorphisms, (∀ i j, e i * e j = e (max i j)) ∧
      (∀ i, res_100 (e i) = A i) ∧ ∀ i, res_100 (1 - e i) = C i := by
  choose e idem h_arg_3848 imC using fun i => int_102.exists_complementary_projection (h i)
  refine ⟨e, fun i j => ?_, h_arg_3848, imC⟩
  rcases le_total i j with hij | hij
  · rw [max_eq_right hij]
    exact (support_le_iff_idempotent_mul_eq (idem i)).1 ((h_arg_3848 j).trans_le ((hA hij).trans (h_arg_3848 i).ge))
  · have := (support_le_iff_idempotent_mul_eq (IsIdempotentElem.one_sub (idem i))).1 ((imC j).trans_le ((hC hij).trans (imC i).ge))
    rw [sub_mul, one_mul, sub_eq_self, mul_sub, mul_one, sub_eq_zero] at this
    rw [max_eq_left hij, ← this]

private theorem range_le_sup_successive_differences {e : ℤ → M.toint_102.admissible_endomorphisms} (small : Tendsto (fun k => Fin_101.eta_100 (res_100 (e k))) atTop (𝓝 0))
    (i : ℤ) : res_100 (e i) ≤ ⨆ l ≥ i, res_100 (e l - e (l + 1)) := by
  refine Fin_101.le_of_eventually_le_sup_vanishing small ((eventually_ge_atTop i).mono fun k hk => ?_)
  induction k, hk using Int.leInduction with
  | base => exact le_sup_right
  | succ k hk ih =>
    refine ih.trans (sup_le le_sup_left ?_)
    have := lie_restriction_add_le_sup (e k - e (k + 1)) (e (k + 1))
    rw [sub_add_cancel] at this
    exact this.trans (sup_le_sup_right (le_iSup₂ (f := fun l (_ : l ≥ i) => res_100 (e l - e (l + 1))) k hk) _)

theorem antitone_rank_difference_bound {A C : ℤ → M.Sub Unit} (hA : Antitone A) (hC : Monotone C) (h : ∀ i, IsCompl (A i) (C i))
    (top : ⨆ i, A i = ⊤) (bot : ⨅ i, A i = ⊥)
    (sq : Summable fun i : ℤ => (i : ℝ) ^ 2 * (Fin_101.eta_100 (A i) - Fin_101.eta_100 (A (i + 1)))) :
    ∃ G : SquareSummableGrading M, (∀ i, G.finrank_le_sum_local_contributions i = A i) ∧ ∀ i, G.weight_lt_of_boundary_bound i = C i := by
  obtain ⟨e, mul, h_arg_3848, imC⟩ := exists_bounded_matrix_chain hA hC h
  have idem : ∀ i, e i * e i = e i := fun i => by rw [mul, max_self]
  have h_loc_21564 := fun i => (projection_difference_mul mul i i).trans (ite_eq_left rfl)
  have h_loc_15078 : ∀ i, Fin_101.eta_100 (res_100 (e i - e (i + 1))) = Fin_101.eta_100 (A i) - Fin_101.eta_100 (A (i + 1)) := fun i => by
    have := Fin_101.rank_add_orthogonal_idempotents (h_loc_21564 i) (idem (i + 1)) (successive_difference_mul_eq_zero mul i)
      ((mul_idempotent_diff mul _ _).trans (ite_eq_right (by omega)))
    rw [sub_add_cancel] at this
    rw [← h_arg_3848 i, ← h_arg_3848 (i + 1)]
    exact eq_sub_of_add_eq this.symm
  have le : ∀ i, A i ≤ ⨆ l ≥ i, res_100 (e l - e (l + 1)) := fun i => (h_arg_3848 i).ge.trans <| range_le_sup_successive_differences
    (by simpa only [bot, Fin_101.val_eq_ratio_multiplier, Fin_101.bottom_weight_eq_zero, h_arg_3848] using CompleteValuedLattice.tendsto_val_iinf hA) i
  let G : SquareSummableGrading M := ⟨fun i => e i - e (i + 1), h_loc_21564, fun i j hij => (projection_difference_mul mul i j).trans (ite_eq_right hij),
    top_le_iff.1 (top.ge.trans (iSup_le fun i => (le i).trans (iSup₂_le fun l _ => le_iSup_of_le l le_rfl))),
    by simpa only [h_loc_15078] using sq⟩
  have ge : ∀ i, G.finrank_le_sum_local_contributions i = A i := fun i => le_antisymm (iSup₂_le fun l hl =>
    ((support_le_iff_idempotent_mul_eq (idem i)).2 ((mul_idempotent_diff mul i l).trans (ite_eq_left hl))).trans (h_arg_3848 i).le) (le i)
  refine ⟨G, ge, fun i => Fin_101.eq_of_le_of_rank_ge (iSup₂_le fun l hl => ?_) ?_⟩
  · refine ((support_le_iff_idempotent_mul_eq (IsIdempotentElem.one_sub (idem i))).2 ?_).trans (imC i).le
    rw [sub_mul, one_mul, sub_eq_self]
    exact (mul_idempotent_diff mul i l).trans (ite_eq_right hl.not_ge)
  · linarith [Fin_101.add_of_is_compl (h i), Fin_101.add_of_is_compl (ge i ▸ G.is_compl_step_of_mass_zero i)]
end SquareSummableGrading

theorem exi_147 {n n' : M.F} (h : Mri_100.compatible_ring_filtrations n n') {δ : ℝ} (hδ : 0 < δ) : ∃ G : SquareSummableGrading M,
    (∀ i : ℤ, G.finrank_le_sum_local_contributions i = n.step (i * δ)) ∧ (∀ i : ℤ, n.exists_computable_theta_level {i * δ} = 0 → G.weight_lt_of_boundary_bound i = n'.step (-(i * δ))) ∧
      ∀ S, Mri_100.filtration_pair_compatible_1 n n' S → ∀ i, Stab (G.π i) S := by
  have mono : Monotone fun i : ℤ => (i : ℝ) * δ := fun i j hij =>
    mul_le_mul_of_nonneg_right (Int.cast_le.2 hij) hδ.le
  obtain ⟨G, ge, lt⟩ := SquareSummableGrading.antitone_rank_difference_bound (A := fun i => n.step (i * δ))
    (C := fun i => ⨆ b ∈ Set.Ioi (-(i * δ)), n'.step b) (n.anti.comp_monotone mono)
    (fun i j hij => biSup_mono fun b hb => (neg_le_neg (mono hij)).trans_lt hb) (fun i => h.is_compl_step_of_compatible _)
    (top_le_iff.1 (n.top.ge.trans (iSup_le fun a => le_iSup_of_le ⌊a / δ⌋
      (n.anti ((le_div_iff₀ hδ).1 (Int.floor_le _))))))
    (le_bot_iff.1 ((le_iInf fun a => iInf_le_of_le ⌈a / δ⌉
      (n.anti ((div_le_iff₀ hδ).1 (Int.le_ceil _)))).trans n.bot.le))
    (n.summable_sq_step_difference hδ)
  refine ⟨G, ge, fun i hi => Fin_101.eq_of_le_of_rank_ge ?_ ?_, fun S hS => (G.subspace_eq_sup_complementary_intersections S).2 fun i => ?_⟩
  · exact (lt i).trans_le (iSup₂_le fun b hb => n'.anti (le_of_lt hb))
  · linarith [Fin_101.add_of_is_compl (h.is_compl_step_of_mass_zero hi), Fin_101.add_of_is_compl (ge i ▸ G.is_compl_step_of_mass_zero i)]
  · rw [ge, lt]
    exact h.compatible_subobject_step_decomposition hS _
end Ari_102.PrimeLocalAnalysis
