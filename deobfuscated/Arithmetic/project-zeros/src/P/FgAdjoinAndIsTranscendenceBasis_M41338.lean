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
  obtain ⟨φ, hφ, happ⟩ := Fin_101.exists_measure_preserving_transform u; rw [← happ]; exact hφ ι S
theorem exists_transform_automorphism (u : M.toint_102.admissible_endomorphismsˣ) : ∃ φ : M.toint_102.Hom M.toint_102,
    ∀ (ι : Type) [Fintype ι] (S : M.Sub ι), φ.app ι S = S.transform_submodule u.1 := by
  obtain ⟨φ, -, happ⟩ := Fin_101.exists_measure_preserving_transform u; exact ⟨φ, fun ι _ S => happ ι S⟩
def unit_action_hom_1 (u : M.toint_102.admissible_endomorphismsˣ) : M.toint_102.Hom M.toint_102 := (exists_transform_automorphism u).choose
theorem transform_automorphism_apply (u : M.toint_102.admissible_endomorphismsˣ) (ι : Type) [Fintype ι] (S : M.Sub ι) : (unit_action_hom_1 u).app ι S =
    S.transform_submodule u.1 := (exists_transform_automorphism u).choose_spec ι S
theorem unit_action_rank_measure (u : M.toint_102.admissible_endomorphismsˣ) (S : M.Sub Unit) : Fin_101.eta_100 (M := M) ((unit_action_hom_1 u).app Unit S)
    = Fin_101.eta_100 S := by
  rw [transform_automorphism_apply]; exact eventually_bounded_unit_ratio u S
def exists_generic_factorization (u : M.toint_102.admissible_endomorphismsˣ) (x : M.F) : M.F := Fin_101.map_mem_cone_of_maps_generators (unit_action_hom_1 u) (unit_action_rank_measure u) x
theorem step_transform (u : M.toint_102.admissible_endomorphismsˣ) (x : M.F) (a : ℝ) : (exists_generic_factorization u x).step a = (x.step a).transform_submodule
    u.1 := transform_automorphism_apply u Unit (x.step a)
theorem unit_action_mul (u u' : M.toint_102.admissible_endomorphismsˣ) (x : M.F) : exists_generic_factorization (u * u') x = exists_generic_factorization u (exists_generic_factorization u' x) := by
  refine Mri_100.ext (funext fun a => ?_)
  rw [step_transform, step_transform, step_transform, Units.val_mul, int_102.Sub.transform_submodule_mul]
theorem generic_factorization_add (u : M.toint_102.admissible_endomorphismsˣ) (x y : M.F) : exists_generic_factorization u (x ⊞₂ y) = exists_generic_factorization u x ⊞₂ exists_generic_factorization u y :=
  Fin_101.map_binary_sum _ _ x y
theorem factorization_smul (u : M.toint_102.admissible_endomorphismsˣ) (c : ℝ≥0) (x : M.F) : exists_generic_factorization u (c • x) = c • exists_generic_factorization u x :=
  Fin_101.map_cone_smul _ _ c x
theorem factorization_preserves_bilinear_form (u : M.toint_102.admissible_endomorphismsˣ) (x y : M.F) : matrix_family_bilinear_form (exists_generic_factorization u x) (exists_generic_factorization u y) = matrix_family_bilinear_form x y :=
  pairing_preserved (Fin_101.isometry_cone_map _ _) (Fin_101.cone_map_zero _ _) x y
theorem fixed_of_stabilizes_steps {u : M.toint_102.admissible_endomorphismsˣ} {x : M.F} (h : ∀ a, Stab u.1 (x.step a)) : exists_generic_factorization u x = x := by
  refine Mri_100.ext (funext fun a => ?_); rw [step_transform]
  exact Fin_101.eq_of_le_of_rank_ge (h a) (eventually_bounded_unit_ratio u _).ge
section Calculus
variable {e f g : M.toint_102.admissible_endomorphisms} {S : M.Sub Unit}
theorem im_real_matrix_mul (f g : M.toint_102.admissible_endomorphisms) : res_100 (f * g) = (res_100 g).transform_submodule f := int_102.Sub.transform_submodule_mul f g ⊤
theorem restriction_mul_le_left (f g : M.toint_102.admissible_endomorphisms) : res_100 (f * g) ≤ res_100 f := int_102.Sub.transform_mul_le_transform f g
theorem lie_restriction_add_le_sup (f g : M.toint_102.admissible_endomorphisms) : res_100 (f + g) ≤ res_100 f ⊔ res_100 g := int_102.Sub.transform_add_le_sup f g ⊤
theorem support_eq_bot_iff_1 : res_100 f = ⊥ ↔ f = 0 := int_102.Sub.transform_top_eq_bot_iff
theorem support_le_iff_idempotent_mul_eq (he : e * e = e) : res_100 f ≤ res_100 e ↔ e * f = f := int_102.Sub.mem_projector_image_iff_fixed he
theorem transform_le_restriction (f : M.toint_102.admissible_endomorphisms) (S : M.Sub Unit) : S.transform_submodule f ≤ res_100 f :=
  int_102.Sub.transform_submodule_mono f le_top
theorem neg_lt_multiplier_im (f : M.toint_102.admissible_endomorphisms) : Fin_101.eta_100 (res_100 f) = Fin_101.exi_111 f := rfl
theorem Stab.exists_bounded_local_ideal_expansion (S : M.Sub Unit) : Stab 0 S := (int_102.Sub.transform_zero S).trans_le bot_le
theorem Stab.tendsto_of_flat_valuation_transfer (S : M.Sub Unit) : Stab 1 S := (int_102.Sub.transform_submodule_one S).le
theorem Stab.mul (hf : Stab f S) (hg : Stab g S) : Stab (f * g) S :=
  (int_102.Sub.transform_submodule_mul f g S).trans_le ((int_102.Sub.transform_submodule_mono f hg).trans hf)
theorem Stab.add (hf : Stab f S) (hg : Stab g S) : Stab (f + g) S :=
  (int_102.Sub.transform_add_le_sup f g S).trans (sup_le hf hg)
theorem Stab.fg_adjoin_and_is_transcendence_basis (hf : Stab f S) (hg : Stab g S) : Stab (f - g) S :=
  (int_102.Sub.transform_le_of_singletons f g S).trans (sup_le hf hg)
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
  · subst h; exact G.idem i
  · exact G.ske_100 i j h
theorem weighted_projection_sum_mul (a : ℤ → M.toint_102.admissible_endomorphisms) {s : Finset ℤ} {i : ℤ} (hi : i ∈ s) :
    (∑ j ∈ s, a j * G.π j) * G.π i = a i * G.π i := by
  rw [Finset.sum_mul, Finset.sum_eq_single_of_mem i hi]
  · rw [mul_assoc, G.idem]
  · intro j _ hj; rw [mul_assoc, G.ske_100 j i hj, mul_zero]
theorem sum_projections_mul_projection {s : Finset ℤ} {i : ℤ} (hi : i ∈ s) : (∑ j ∈ s, G.π j) * G.π i = G.π i := by
  simpa using G.weighted_projection_sum_mul (fun _ => 1) hi
theorem projection_sum_mul_of_subset {s t : Finset ℤ} (h : s ⊆ t) : (∑ j ∈ t, G.π j) * ∑ j ∈ s, G.π j = ∑ j ∈ s,
    G.π j := by
  rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun i hi => G.sum_projections_mul_projection (h hi)
private theorem restricted_representation_rank_bound (s : Finset ℤ) :
    Fin_101.exi_111 (∑ i ∈ s, G.π i) = ∑ i ∈ s, Fin_101.eta_100 (res_100 (G.π i)) := by
  induction s using Finset.induction_on with
  | empty => simp [Fin_101.minor_rank_eq_zero_iff]
  | insert a s ha ih =>
    rw [Finset.sum_insert ha, Finset.sum_insert ha, ← ih]
    refine Fin_101.rank_add_orthogonal_idempotents (G.idem a) (G.projection_sum_mul_of_subset subset_rfl) ?_ ?_
    · rw [Finset.mul_sum]
      exact Finset.sum_eq_zero fun j hj => G.ske_100 a j (by rintro rfl; exact ha hj)
    · rw [Finset.sum_mul]
      exact Finset.sum_eq_zero fun j hj => G.ske_100 j a (by rintro rfl; exact ha hj)
theorem summable_restricted_projections : Summable fun i : ℤ => Fin_101.eta_100 (res_100 (G.π i)) := by
  refine summable_of_sum_le (c := M.paired_integrals_eq_diagonal) (fun _ => Fin_101.subspace_measure_nonneg_1 _) fun s => ?_; rw [← G.restricted_representation_rank_bound]
  exact Fin_101.ratio_multiplier_mono le_top
theorem tendsto_projection_remainder : Tendsto (fun s : Finset ℤ => Fin_101.exi_111 (1 - ∑ i ∈ s, G.π i)) atTop (𝓝
    0) := by
  have htop : M.paired_integrals_eq_diagonal ≤ ∑' i, Fin_101.eta_100 (res_100 (G.π i)) := by
    have := CompleteValuedLattice.valuation_sup_le_tsum (L := M.Sub Unit) (a := fun i => res_100 (G.π i)) G.summable_restricted_projections
    rwa [G.total] at this
  have hle : ∑' i, Fin_101.eta_100 (res_100 (G.π i)) ≤ M.paired_integrals_eq_diagonal :=
    G.summable_restricted_projections.tsum_le_of_sum_le fun s => by rw [← G.restricted_representation_rank_bound]; exact Fin_101.ratio_multiplier_mono le_top
  have key : ∀ s : Finset ℤ,
      Fin_101.exi_111 (1 - ∑ i ∈ s, G.π i) = M.paired_integrals_eq_diagonal - ∑ i ∈ s, Fin_101.eta_100 (res_100 (G.π i)) := fun s => by
    have h := Fin_101.add_of_is_compl
      (int_102.Sub.idempotent_images_complementary (ι := Unit) (G.projection_sum_mul_of_subset (subset_refl s)))
    rw [← G.restricted_representation_rank_bound]; simp only [Fin_101.exi_111]; linarith
  simp_rw [key]
  have := (tendsto_const_nhds (x := M.paired_integrals_eq_diagonal)).sub G.summable_restricted_projections.hasSum
  rwa [le_antisymm hle htop, sub_self] at this
theorem summable_weighted_projection_rank (t : ℝ) : Summable fun i : ℤ => (i + t) ^ 2 * Fin_101.eta_100 (res_100 (G.π i)) := by
  refine Summable.of_nonneg_of_le (fun i => mul_nonneg (sq_nonneg _) (Fin_101.subspace_measure_nonneg_1 _))
    (fun i => ?_) ((G.sq.mul_left 2).add (G.summable_restricted_projections.mul_left (2 * t ^ 2)))
  have := Fin_101.subspace_measure_nonneg_1 (res_100 (G.π i)); nlinarith [sq_nonneg ((i : ℝ) - t)]
theorem restrict_eq_iSup_projections (f : M.toint_102.admissible_endomorphisms) : res_100 f = ⨆ i, res_100 (f * G.π i) := by
  refine le_antisymm ?_ (iSup_le fun i => restriction_mul_le_left f _)
  refine Fin_101.le_of_eventually_le_sup_vanishing (l := atTop)
    (T := fun s : Finset ℤ => res_100 (f * (1 - ∑ i ∈ s, G.π i))) ?_ (Eventually.of_forall fun s => ?_)
  · exact squeeze_zero (fun _ => Fin_101.subspace_measure_nonneg_1 _) (fun s => (Fin_101.rank_mul_le_both _ _).2)
      G.tendsto_projection_remainder
  · calc res_100 f = res_100 (∑ i ∈ s, f * G.π i + f * (1 - ∑ i ∈ s, G.π i)) := by
          rw [← Finset.mul_sum, ← mul_add, add_sub_cancel, mul_one]
      _ ≤ res_100 (∑ i ∈ s, f * G.π i) ⊔ res_100 (f * (1 - ∑ i ∈ s, G.π i)) := lie_restriction_add_le_sup _ _
      _ ≤ (⨆ i, res_100 (f * G.π i)) ⊔ res_100 (f * (1 - ∑ i ∈ s, G.π i)) :=
          sup_le_sup_right (int_102.Sub.transform_sum_le fun i _ => le_iSup (fun i => res_100 (f * G.π i)) i) _
theorem ext_of_mul_proj_eq {f g : M.toint_102.admissible_endomorphisms} (h : ∀ i, f * G.π i = g * G.π i) : f = g := by
  rw [← sub_eq_zero]
  refine eq_zero_of_eventual_rank_bound G.tendsto_projection_remainder (Eventually.of_forall fun s => ?_)
  have : f - g = (f - g) * (1 - ∑ i ∈ s, G.π i) := by
    rw [mul_sub, mul_one, Finset.mul_sum, Finset.sum_eq_zero fun i _ => ?_, sub_zero]
    rw [sub_mul, h, sub_self]
  rw [this]; exact (Fin_101.rank_mul_le_both _ _).2
theorem ext_of_projections {f g : M.toint_102.admissible_endomorphisms} (h : ∀ i, G.π i * f = G.π i * g) : f = g := by
  rw [← sub_eq_zero]
  refine eq_zero_of_eventual_rank_bound G.tendsto_projection_remainder (Eventually.of_forall fun s => ?_)
  have : f - g = (1 - ∑ i ∈ s, G.π i) * (f - g) := by
    rw [sub_mul, one_mul, Finset.sum_mul, Finset.sum_eq_zero fun i _ => ?_, sub_zero]
    rw [mul_sub, h, sub_self]
  rw [this]; exact (Fin_101.rank_mul_le_both _ _).1
theorem exi_105 (a : ℤ → M.toint_102.admissible_endomorphisms) : ∃ u : M.toint_102.admissible_endomorphisms, ∀ i, u * G.π i = a i * G.π i := by
  obtain ⟨u, hu⟩ := Fin_101.exi_132 (fun i => a i * G.π i)
    (Summable.of_nonneg_of_le (fun _ => Fin_101.rel_100 _) (fun i => (Fin_101.rank_mul_le_both _ _).2)
        G.summable_restricted_projections)
  refine ⟨u, fun i => sub_eq_zero.1 (eq_zero_of_eventual_rank_bound hu ?_)⟩
  filter_upwards [Filter.eventually_ge_atTop {i}] with s hs
  have : u * G.π i - a i * G.π i = -((∑ j ∈ s, a j * G.π j - u) * G.π i) := by
    rw [sub_mul, G.weighted_projection_sum_mul a (hs (Finset.mem_singleton_self i))]; abel
  rw [this, Fin_101.minor_rank_neg]; exact (Fin_101.rank_mul_le_both _ _).1
def fif_100 (f : ℤ → K) : M.toint_102.admissible_endomorphisms := (G.exi_105 fun i => f i • 1).choose
theorem spectral_sum_mul_projection (f : ℤ → K) (i : ℤ) : G.fif_100 f * G.π i = f i • G.π i := by
  have := (G.exi_105 fun i => f i • (1 : M.toint_102.admissible_endomorphisms)).choose_spec i
  rw [smul_mul_assoc, one_mul] at this; exact this
theorem projection_mul_spectral_sum (f : ℤ → K) (i : ℤ) : G.π i * G.fif_100 f = f i • G.π i := by
  refine G.ext_of_mul_proj_eq fun j => ?_
  rw [mul_assoc, G.spectral_sum_mul_projection, mul_smul_comm, smul_mul_assoc, G.graded_projection_mul]; split_ifs with h
  · rw [h]
  · simp
theorem map_pointwise_mul (f g : ℤ → K) : G.fif_100 (f * g) = G.fif_100 f * G.fif_100 g := by
  refine G.ext_of_mul_proj_eq fun i => ?_
  rw [G.spectral_sum_mul_projection, mul_assoc, G.spectral_sum_mul_projection, mul_smul_comm, G.spectral_sum_mul_projection, smul_smul, Pi.mul_apply,
      mul_comm]
theorem family_bound_add_2 (f g : ℤ → K) : G.fif_100 (f + g) = G.fif_100 f + G.fif_100 g := by
  refine G.ext_of_mul_proj_eq fun i => ?_
  rw [G.spectral_sum_mul_projection, add_mul, G.spectral_sum_mul_projection, G.spectral_sum_mul_projection, Pi.add_apply, add_smul]
theorem family_map_smul (c : K) (f : ℤ → K) : G.fif_100 (c • f) = c • G.fif_100 f := by
  refine G.ext_of_mul_proj_eq fun i => ?_
  rw [G.spectral_sum_mul_projection, smul_mul_assoc, G.spectral_sum_mul_projection, smul_smul, Pi.smul_apply, smul_eq_mul]
theorem finite_family_bound_one : G.fif_100 1 = 1 := by
  refine G.ext_of_mul_proj_eq fun i => ?_; rw [G.spectral_sum_mul_projection, one_mul, Pi.one_apply, one_smul]
theorem stable_of_stable_blocks_1 {f : M.toint_102.admissible_endomorphisms} {S : M.Sub Unit} (h : ∀ i j, Stab (G.π i * f * G.π j)
    S) :
    Stab f S := by
  refine Fin_101.le_of_eventually_le_sup_vanishing (l := atTop)
    (T := fun s : Finset ℤ => res_100 (f - (∑ i ∈ s, G.π i) * f * ∑ i ∈ s, G.π i)) ?_
    (Eventually.of_forall fun s => ?_)
  · refine squeeze_zero (fun _ => Fin_101.subspace_measure_nonneg_1 _) (fun s => ?_)
      (by simpa using G.tendsto_projection_remainder.const_mul 2)
    set e := ∑ i ∈ s, G.π i; have : f - e * f * e = (1 - e) * f + e * f * (1 - e) := by noncomm_ring
    change Fin_101.exi_111 _ ≤ _; rw [this]
    linarith [Fin_101.rank_add_le_of_sup_le ((1 - e) * f) (e * f * (1 - e)), (Fin_101.rank_mul_le_both (1 - e) f).1,
      (Fin_101.rank_mul_le_both (e * f) (1 - e)).2]
  · set e := ∑ i ∈ s, G.π i
    have hS : Stab (e * f * e) S := by
      simp only [e, Finset.sum_mul, Finset.mul_sum]
      exact Stab.pol_100 fun i _ => Stab.pol_100 fun j _ => h _ _
    calc S.transform_submodule f = S.transform_submodule (e * f * e + (f - e * f * e)) := by rw [add_sub_cancel]
      _ ≤ S.transform_submodule (e * f * e) ⊔ S.transform_submodule (f - e * f * e) := int_102.Sub.transform_add_le_sup _ _ _
      _ ≤ S ⊔ res_100 (f - e * f * e) := sup_le_sup hS (transform_le_restriction _ _)
theorem stable_of_stable_blocks {f : M.toint_102.admissible_endomorphisms} {S : M.Sub Unit} (h : ∀ i j, Stab (G.π i * f * G.π j) S)
    (h_arg_9023 : ∀ i, Stab (G.π i) S) : Stab f S := G.stable_of_stable_blocks_1 h
theorem sta_104 {S : M.Sub Unit} (hS : ∀ i, Stab (G.π i) S) (f : ℤ → K) : Stab (G.fif_100 f) S := by
  refine G.stable_of_stable_blocks_1 fun i j => ?_; rw [G.projection_mul_spectral_sum, smul_mul_assoc]
  exact ((hS i).mul (hS j)).smul _
def thi_100 (s : Set ℤ) : M.toint_102.admissible_endomorphisms := G.fif_100 (s.indicator 1)
open Classical in
theorem projection_sum_mul_projection (s : Set ℤ) (i : ℤ) : G.thi_100 s * G.π i = if i ∈ s then G.π i else 0 := by
  rw [thi_100, G.spectral_sum_mul_projection]; by_cases h : i ∈ s <;> simp [h]
theorem frame_matrix_mul (s t : Set ℤ) : G.thi_100 s * G.thi_100 t = G.thi_100 (s ∩ t) := by
  rw [thi_100, thi_100, thi_100, ← G.map_pointwise_mul, Set.inter_indicator_one]
theorem frame_matrix_idempotent (s : Set ℤ) : G.thi_100 s * G.thi_100 s = G.thi_100 s := by rw [frame_matrix_mul, Set.inter_self]
theorem one_sub_frame_eq_compl (s : Set ℤ) : 1 -                  G.thi_100 s = G.thi_100 sᶜ := by
  refine G.ext_of_mul_proj_eq fun i => ?_; rw [sub_mul, one_mul, G.projection_sum_mul_projection,             G.projection_sum_mul_projection]
  by_cases h : i ∈ s <;> simp [h]
theorem frame_matrix_singleton (i : ℤ) : G.thi_100 {i} =                G.π i := by
  refine G.ext_of_mul_proj_eq fun j => ?_; rw [G.projection_sum_mul_projection, G.graded_projection_mul];                   by_cases h : j = i
  · subst h; simp
  · simp [h, Ne.symm h]
theorem tail_projection_sub_successor (i : ℤ) : G.thi_100 (Set.Ici i) - G.thi_100 (Set.Ici (i + 1)) = G.π i := by
  refine G.ext_of_mul_proj_eq fun j => ?_; rw [sub_mul, G.projection_sum_mul_projection, G.projection_sum_mul_projection, G.graded_projection_mul]
  simp only [Set.mem_Ici]; by_cases h1 : i = j
  · subst h1; simp
  · by_cases h2 : i + 1 ≤ j
    · simp [h1, h2, show i ≤ j by omega]
    · simp [h1, h2, show ¬i ≤ j by omega]
theorem transform_projection_eq_supremum (f : M.toint_102.admissible_endomorphisms) (s : Set ℤ) : (res_100 (G.thi_100 s)).transform_submodule f = ⨆ l ∈ s, res_100 (f *
    G.π l) := by
  rw [← im_real_matrix_mul, G.restrict_eq_iSup_projections]; refine iSup_congr fun l => ?_; rw [mul_assoc, G.projection_sum_mul_projection]
  by_cases h : l ∈ s
  · rw [iSup_pos h]; simp only [h, ↓reduceIte]
  · rw [iSup_neg h]; simp only [h, ↓reduceIte, mul_zero]; exact support_eq_bot_iff_1.2 rfl
theorem dis_114 (s : Set ℤ) : res_100 (G.thi_100 s) = ⨆ l ∈ s, res_100 (G.π l) := by
  simpa [int_102.Sub.transform_submodule_one] using G.transform_projection_eq_supremum 1 s
theorem local_contribution_eq_tail_norm (i : ℤ) : G.finrank_le_sum_local_contributions i = res_100 (G.thi_100 (Set.Ici i)) := (G.dis_114 _).symm
theorem symmetric_theta_factorization (i : ℤ) : G.weight_lt_of_boundary_bound i = res_100 (G.thi_100 (Set.Iio i)) := (G.dis_114 _).symm
theorem local_rank_antitone : Antitone G.finrank_le_sum_local_contributions := fun i j h => iSup₂_mono' fun l hl => ⟨l, h.trans hl, le_rfl⟩
theorem boundary_weight_monotone : Monotone G.weight_lt_of_boundary_bound :=
  fun i j h => iSup₂_mono' fun l hl => ⟨l, lt_of_lt_of_le hl h, le_rfl⟩
theorem restrict_representation_le {i l : ℤ} (h : i ≤ l) : res_100 (G.π l) ≤ G.finrank_le_sum_local_contributions i := le_iSup₂_of_le l h le_rfl
theorem representation_le_weight_of_lt {i l : ℤ} (h : l < i) : res_100 (G.π l) ≤ G.weight_lt_of_boundary_bound i := le_iSup₂_of_le l h le_rfl
theorem is_compl_step_of_mass_zero (i : ℤ) : IsCompl (G.finrank_le_sum_local_contributions i) (G.weight_lt_of_boundary_bound i) := by
  rw [G.local_contribution_eq_tail_norm, G.symmetric_theta_factorization, ← Set.compl_Ici, ← G.one_sub_frame_eq_compl]; exact int_102.Sub.idempotent_images_complementary (G.frame_matrix_idempotent _)
theorem transform_tail_eq_supremum (f : M.toint_102.admissible_endomorphisms) (i : ℤ) : (G.finrank_le_sum_local_contributions i).transform_submodule f = ⨆ l ≥ i, res_100 (f * G.π l) := by
  rw [G.local_contribution_eq_tail_norm]; exact G.transform_projection_eq_supremum f _
theorem transform_eq_sup_projections (f : M.toint_102.admissible_endomorphisms) (i : ℤ) : (G.weight_lt_of_boundary_bound i).transform_submodule f = ⨆ l < i, res_100 (f * G.π l) := by
  rw [G.symmetric_theta_factorization]; exact G.transform_projection_eq_supremum f _
theorem subspace_eq_sup_complementary_intersections (S : M.Sub Unit) : (∀ i, Stab (G.π i) S) ↔ ∀ i, S = S ⊓ G.finrank_le_sum_local_contributions i ⊔ S ⊓ G.weight_lt_of_boundary_bound i
    := by
  have key : ∀ i, Stab (G.thi_100 (Set.Ici i)) S ↔ S = S ⊓ G.finrank_le_sum_local_contributions i ⊔ S ⊓ G.weight_lt_of_boundary_bound i := fun i => by
    rw [G.local_contribution_eq_tail_norm, G.symmetric_theta_factorization, ← Set.compl_Ici, ← G.one_sub_frame_eq_compl]; exact int_102.invariant_iff_inf_sup_complement (G.frame_matrix_idempotent _) S
  simp only [← key]
  exact ⟨fun h i => G.sta_104 h _, fun h i => G.tail_projection_sub_successor i ▸ (h i).fg_adjoin_and_is_transcendence_basis (h (i + 1))⟩
def aeval_map_subring : SquareSummableGrading M where
  π i := G.π (-i - 1)
  idem _ := G.idem _
  ske_100 i j h := G.ske_100 _ _ (by omega)
  total := top_le_iff.1 (G.total.ge.trans (iSup_le fun i => le_iSup_of_le (-i - 1) (by simp)))
  sq := by
    have inj : Function.Injective fun i : ℤ => -i - 1 := fun i j (h : -i - 1 = -j - 1) => by omega
    simpa [Function.comp_def] using (G.summable_weighted_projection_rank 1).comp_injective inj
theorem dual_tail_eq_negative_weight (i : ℤ) : G.aeval_map_subring.finrank_le_sum_local_contributions i = G.weight_lt_of_boundary_bound (-i) := by
  refine le_antisymm (iSup₂_le fun l hl => G.representation_le_weight_of_lt (by omega)) (iSup₂_le fun l hl => ?_)
  refine le_iSup₂_of_le (-l - 1) (by omega) ?_
  show res_100 (G.π l) ≤ res_100 (G.π (-(-l - 1) - 1)); rw [show -(-l - 1) - 1 = l by omega]
theorem frame_rank_eq_sum (s : Set ℤ) : Fin_101.eta_100 (res_100 (G.thi_100 s)) ≤ ∑' l, s.indicator (fun l => Fin_101.eta_100 (res_100
    (G.π l))) l := by
  have ha : ∀ l, Fin_101.eta_100 (⨆ (_ : l ∈ s), res_100 (G.π l)) = s.indicator (fun l => Fin_101.eta_100 (res_100 (G.π l)))
      l := by
    intro l; by_cases h : l ∈ s
    · rw [iSup_pos h, Set.indicator_of_mem h]
    · rw [iSup_neg h, Fin_101.bottom_weight_eq_zero]; exact (Set.indicator_apply_eq_zero.2 fun h' => absurd h' h).symm
  have hs : Summable fun l => Fin_101.eta_100 (⨆ (_ : l ∈ s), res_100 (G.π l)) :=
    (G.summable_restricted_projections.indicator s).congr fun l => (ha l).symm
  rw [G.dis_114, ← tsum_congr ha]
  exact CompleteValuedLattice.valuation_sup_le_tsum (L := M.Sub Unit) (a := fun l => ⨆ (_ : l ∈ s), res_100 (G.π l)) hs
theorem tendsto_mul_tail_rank_zero : Tendsto (fun n : ℕ => (n : ℝ) * Fin_101.eta_100 (G.finrank_le_sum_local_contributions n)) atTop (𝓝 0) := by
  set c := fun l : ℤ => (l : ℝ) ^ 2 * Fin_101.eta_100 (res_100 (G.π l))
  have c0 : ∀ l, 0 ≤ c l := fun l => mul_nonneg (sq_nonneg _) (Fin_101.subspace_measure_nonneg_1 _)
  have tail : Tendsto (fun n : ℕ => ∑' l, (Set.Ici (n : ℤ)).indicator c l) atTop (𝓝 0) := by
    have := tendsto_tsum_of_dominated_convergence (𝓕 := atTop)
      (f := fun (n : ℕ) l => (Set.Ici (n : ℤ)).indicator c l) (g := fun _ => (0 : ℝ)) (bound := c)
          G.sq
      (fun l => tendsto_const_nhds.congr' ?_) (Eventually.of_forall fun n l => ?_)
    · simpa using this
    · filter_upwards [eventually_gt_atTop l.toNat] with n hn
      exact (Set.indicator_apply_eq_zero.2 fun h => absurd (Set.mem_Ici.1 h) (by omega)).symm
    · rw [Real.norm_eq_abs, abs_of_nonneg (Set.indicator_nonneg (fun l _ => c0 l) l)]
      exact Set.indicator_le_self' (fun l _ => c0 l) l
  refine squeeze_zero (fun n => mul_nonneg n.cast_nonneg (Fin_101.subspace_measure_nonneg_1 _)) (fun n => ?_) tail
  rw [G.local_contribution_eq_tail_norm]; refine (mul_le_mul_of_nonneg_left (G.frame_rank_eq_sum _) n.cast_nonneg).trans ?_
  rw [← tsum_mul_left]
  refine Summable.tsum_le_tsum (fun l => ?_) ((G.summable_restricted_projections.indicator _).mul_left _)
      (G.sq.indicator _)
  by_cases h : l ∈ Set.Ici (n : ℤ)
  · have hn : (n : ℤ) ≤ l ^ 2 := by
      rcases (show l = 0 ∨ 1 ≤ l by have := Set.mem_Ici.1 h; omega) with rfl | hl
      · have := Set.mem_Ici.1 h; simp; omega
      · nlinarith [Set.mem_Ici.1 h]
    simp only [Set.indicator_of_mem h, c]
    exact mul_le_mul_of_nonneg_right (by exact_mod_cast hn) (Fin_101.subspace_measure_nonneg_1 _)
  · simp [h]
theorem sup_local_contributions_eq_top : ⨆ i, G.finrank_le_sum_local_contributions i = ⊤ :=
  top_le_iff.1 (G.total.ge.trans (iSup_le fun i => (G.restrict_representation_le le_rfl).trans (le_iSup G.finrank_le_sum_local_contributions i)))
theorem local_submodules_intersection_eq_bot : ⨅ i, G.finrank_le_sum_local_contributions i = ⊥ := by
  have hl : Tendsto (fun n : ℕ => Fin_101.eta_100 (G.finrank_le_sum_local_contributions n)) atTop (𝓝 0) :=
    squeeze_zero' (Eventually.of_forall fun _ => Fin_101.subspace_measure_nonneg_1 _)
      ((eventually_ge_atTop 1).mono fun n hn =>
        le_mul_of_one_le_left (Fin_101.subspace_measure_nonneg_1 _) (by exact_mod_cast hn)) G.tendsto_mul_tail_rank_zero
  have h0 : Fin_101.eta_100 (⨅ i, G.finrank_le_sum_local_contributions i) ≤ 0 :=
    ge_of_tendsto hl (Eventually.of_forall fun n => Fin_101.ratio_multiplier_mono (iInf_le _ _))
  exact (Fin_101.eq_of_le_of_rank_ge bot_le (h0.trans Fin_101.bottom_weight_eq_zero.ge)).symm
private theorem integrable_on_positive_tail_rank : IntegrableOn (fun a : ℝ => a * Fin_101.eta_100 (G.finrank_le_sum_local_contributions ⌈a - 1 / 2⌉))
    (Set.Ioi 0) := by
  have anti : Antitone fun a : ℝ => Fin_101.eta_100 (G.finrank_le_sum_local_contributions ⌈a - 1 / 2⌉) := fun a b h =>
    Fin_101.ratio_multiplier_mono (G.local_rank_antitone (Int.ceil_mono (by linarith)))
  refine antitone_indicator_sum_bound (r := fun l : ℤ => (l : ℝ) + 1 / 2) (fun l => Fin_101.subspace_measure_nonneg_1 (res_100
      (G.π l)))
    (G.summable_weighted_projection_rank (1 / 2)) anti (fun _ => Fin_101.subspace_measure_nonneg_1 _) fun a _ => ?_
  rw [G.local_contribution_eq_tail_norm]; refine (ENNReal.ofReal_le_ofReal (G.frame_rank_eq_sum _)).trans (le_of_eq ?_)
  rw [ENNReal.ofReal_tsum_of_nonneg (fun _ => Set.indicator_nonneg (fun _ _ => Fin_101.subspace_measure_nonneg_1 _) _)
    (G.summable_restricted_projections.indicator _)]
  refine tsum_congr fun l => ?_; by_cases h : a ≤ (l : ℝ) + 1 / 2
  · have hl : l ∈ Set.Ici ⌈a - 1 / 2⌉ := Set.mem_Ici.2 (Int.ceil_le.2 (by linarith))
    rw [Set.indicator_of_mem hl, Set.indicator_of_mem (Set.mem_Iic.2 h)]
  · have hl : l ∉ Set.Ici ⌈a - 1 / 2⌉ := fun hl => h (by linarith [Int.ceil_le.1 (Set.mem_Ici.1
      hl)])
    rw [Set.indicator_apply_eq_zero.2 fun h' => absurd h' hl, ENNReal.ofReal_zero,
      Set.indicator_apply_eq_zero.2 fun h' => absurd (Set.mem_Iic.1 h') h]
theorem complete_rounded_filtration : IsCompleteFiltration fun a : ℝ => G.finrank_le_sum_local_contributions ⌈a - 1 / 2⌉ := by
  have anti : Antitone fun a : ℝ => G.finrank_le_sum_local_contributions ⌈a - 1 / 2⌉ := fun a b h =>
    G.local_rank_antitone (Int.ceil_mono (by linarith))
  refine ⟨anti, fun a => ?_, ?_, ?_, G.integrable_on_positive_tail_rank, ?_⟩
  · refine le_antisymm (le_iInf₂ fun b hb => anti (le_of_lt hb)) ?_
    have hc : (⌈a - 1 / 2⌉ : ℝ) - 1 / 2 < a := by linarith [Int.ceil_lt_add_one (a - 1 / 2)]
    obtain ⟨b, hb1, hb2⟩ := exists_between hc
    exact iInf₂_le_of_le b hb2 (G.local_rank_antitone (Int.le_ceil_iff.2 (by linarith)))
  · refine top_le_iff.1 (G.sup_local_contributions_eq_top.ge.trans (iSup_le fun i : ℤ => ?_))
    refine le_iSup_of_le ((i : ℝ) + 1 / 2) ?_
    simp only [add_sub_cancel_right, Int.ceil_intCast, le_refl]
  · refine le_bot_iff.1 ((le_iInf fun i : ℤ => ?_).trans G.local_submodules_intersection_eq_bot.le)
    refine iInf_le_of_le ((i : ℝ) + 1 / 2) ?_
    simp only [add_sub_cancel_right, Int.ceil_intCast, le_refl]
  ·
    have hr : IntegrableOn (fun a : ℝ => -a * Fin_101.eta_100 (G.aeval_map_subring.finrank_le_sum_local_contributions ⌈-a - 1 / 2⌉)) (Set.Iio 0) :=
      IntegrableOn.comp_neg_Iio (f := fun a : ℝ => a * Fin_101.eta_100 (G.aeval_map_subring.finrank_le_sum_local_contributions ⌈a - 1 / 2⌉))
        (by rw [neg_zero]; exact G.aeval_map_subring.integrable_on_positive_tail_rank)
    have anticommute : Antitone fun a : ℝ => val (G.finrank_le_sum_local_contributions ⌈a - 1 / 2⌉) := fun a b h => Fin_101.ratio_multiplier_mono (anti h)
    refine hr.mono' (measurable_id.mul (measurable_const.sub anticommute.measurable)).aestronglyMeasurable
      (ae_restrict_of_forall_mem measurableSet_Iio fun a ha => ?_)
    have hc := Fin_101.add_of_is_compl (G.is_compl_step_of_mass_zero ⌈a - 1 / 2⌉)
    have hle : Fin_101.eta_100 (G.weight_lt_of_boundary_bound ⌈a - 1 / 2⌉) ≤ Fin_101.eta_100 (G.aeval_map_subring.finrank_le_sum_local_contributions ⌈-a - 1 / 2⌉) := by
      rw [dual_tail_eq_negative_weight]; refine Fin_101.ratio_multiplier_mono (G.boundary_weight_monotone ?_); rw [le_neg, Int.ceil_le]; push_cast
      linarith [Int.ceil_lt_add_one (a - 1 / 2)]
    rw [Fin_101.weight_integral_eq_double_sum, Fin_101.val_eq_ratio_multiplier, norm_mul, Real.norm_of_nonpos ha.le,
      Real.norm_of_nonneg (sub_nonneg.2 (show Fin_101.eta_100 _ ≤ M.paired_integrals_eq_diagonal from Fin_101.ratio_multiplier_mono le_top))]
    exact mul_le_mul_of_nonneg_left (by linarith) (neg_nonneg.2 ha.le)
theorem complete_half_integer_filtration : IsCompleteFiltration fun a : ℝ => G.weight_lt_of_boundary_bound (-⌈a - 1 / 2⌉) := by
  simpa only [dual_tail_eq_negative_weight] using G.aeval_map_subring.complete_rounded_filtration
def coordinate_weight : M.F := G.complete_rounded_filtration.adjoint_sub_eq_smul_imaginary_unit
def w' : M.F := G.complete_half_integer_filtration.adjoint_sub_eq_smul_imaginary_unit
theorem coordinate_weight_step_eq_ceil (a : ℝ) : G.coordinate_weight.step a = G.finrank_le_sum_local_contributions ⌈a - 1 / 2⌉ := rfl
theorem step_eq_weight_neg_ceil (a : ℝ) : G.w'.step a = G.weight_lt_of_boundary_bound (-⌈a - 1 / 2⌉) := rfl
theorem paired_weights_add_eq_zero : Mri_100.compatible_ring_filtrations G.coordinate_weight G.w' := by
  have dense : Dense (Set.range fun i : ℤ => (i : ℝ) + 1 / 2)ᶜ := (Set.countable_range
      _).dense_compl ℝ
  refine Mri_100.compatible_of_dense_complements dense fun a ha => ?_
  have eva_108 : ∀ i : ℤ, a ≠ i + 1 / 2 := fun i h => ha ⟨i, h.symm⟩
  have key : ⌈-a - 1 / 2⌉ = -⌈a - 1 / 2⌉ := by
    have h1 := Int.ceil_lt_add_one (a - 1 / 2)
    have h2 : a - 1 / 2 < ⌈a - 1 / 2⌉ :=
      lt_of_le_of_ne (Int.le_ceil _) fun h => eva_108 ⌈a - 1 / 2⌉ (by linarith)
    rw [Int.ceil_eq_iff]; push_cast; constructor <;> linarith
  rw [coordinate_weight_step_eq_ceil, step_eq_weight_neg_ceil, key, neg_neg]; exact G.is_compl_step_of_mass_zero _
theorem com_101 (S : M.Sub Unit) : Mri_100.filtration_pair_compatible_1 G.coordinate_weight G.w' S ↔ ∀ i, Stab (G.π i) S := by
  rw [subspace_eq_sup_complementary_intersections]; constructor
  · intro h i; have hs := G.paired_weights_add_eq_zero.compatible_subobject_step_decomposition h ((i : ℝ) + 1 / 2)
    rw [coordinate_weight_step_eq_ceil, add_sub_cancel_right, Int.ceil_intCast] at hs
    refine le_antisymm (hs.le.trans (sup_le_sup_left (inf_le_inf_left S (iSup₂_le fun b hb => ?_))
        _))
      (sup_le inf_le_left inf_le_left)
    rw [step_eq_weight_neg_ceil]; refine G.boundary_weight_monotone ?_; rw [neg_le, Int.le_ceil_iff]; push_cast
    linarith [Set.mem_Ioi.1 hb]
  · intro h
    refine (G.paired_weights_add_eq_zero.com_101 S).2 fun a _ => le_antisymm ?_ (sup_le inf_le_left inf_le_left)
    rw [coordinate_weight_step_eq_ceil, step_eq_weight_neg_ceil]
    refine (h ⌈a - 1 / 2⌉).le.trans (sup_le_sup_left (inf_le_inf_left S (G.boundary_weight_monotone ?_)) _)
    rw [le_neg, Int.ceil_le]; push_cast; linarith [Int.ceil_lt_add_one (a - 1 / 2)]
theorem DifferentialComparisonFamily.upper_step_eq_bot_of_ge {G : SquareSummableGrading M} {n : ℕ} (h : G.DifferentialComparisonFamily n) {i : ℤ} (hi : n ≤ i) : G.finrank_le_sum_local_contributions i = ⊥ :=
  iSup₂_eq_bot.2 fun l hl => by rw [h l (Or.inr (by omega)), support_eq_bot_iff_1.2 rfl]
theorem DifferentialComparisonFamily.lower_step_eq_bot_of_le_neg {G : SquareSummableGrading M} {n : ℕ} (h : G.DifferentialComparisonFamily n) {i : ℤ} (hi : i ≤ -n) : G.weight_lt_of_boundary_bound i = ⊥ :=
  iSup₂_eq_bot.2 fun l hl => by rw [h l (Or.inl (by omega)), support_eq_bot_iff_1.2 rfl]
theorem DifferentialComparisonFamily.upper_step_eq_top_of_le_neg {G : SquareSummableGrading M} {n : ℕ} (h : G.DifferentialComparisonFamily n) {i : ℤ} (hi : i ≤ -n) : G.finrank_le_sum_local_contributions i = ⊤ := by
  simpa [h.lower_step_eq_bot_of_le_neg hi] using (G.is_compl_step_of_mass_zero i).sup_eq_top
theorem DifferentialComparisonFamily.integral_filtration_double_weight {G : SquareSummableGrading M} {n : ℕ} (h : G.DifferentialComparisonFamily n) (m : ℕ) : is_bounded_integral_filtration (((2 * m : ℕ) : ℝ≥0) • G.coordinate_weight)
    (2 * m * n) := by
  rcases Nat.eq_zero_or_pos m with rfl | hm
  · simpa using is_bounded_integral_filtration.exists_bounded_local_ideal_expansion
  have pos : (0 : ℝ) < 2 * m := by positivity
  have step : ∀ a, (((2 * m : ℕ) : ℝ≥0) • G.coordinate_weight).step a = G.finrank_le_sum_local_contributions ⌈a / (2 * m) - 1 / 2⌉ := fun a => by
    rw [Mri_100.smul_step_bounds (by positivity), coordinate_weight_step_eq_ceil]
    simp
  have ceil : ∀ (a : ℝ) (k : ℤ), ⌈a / (2 * m) - 1 / 2⌉ ≤ k ↔ a ≤ (2 * m * k + m : ℤ) := fun a k =>
      by
    rw [Int.ceil_le, sub_le_iff_le_add, div_le_iff₀ pos]; push_cast
    constructor <;> intro h <;> linarith
  simp only [is_bounded_integral_filtration, step]
  refine ⟨fun a => congrArg G.finrank_le_sum_local_contributions (eq_of_forall_ge_iff fun k => ?_), h.upper_step_eq_top_of_le_neg ?_, h.upper_step_eq_bot_of_ge ?_⟩
  · rw [ceil, ceil, ← Int.ceil_le, Int.cast_le]
  · rw [ceil]; push_cast; linarith
  · rw [← Int.sub_one_lt_iff, ← not_le, ceil, not_le]; push_cast; linarith
section Chain
variable {A : Type*} [Ring A] {e : ℤ → A} (mul : ∀ i j, e i * e j = e (max i j))
include mul
private theorem mul_idempotent_diff (i l : ℤ) : e i * (e l - e (l + 1)) = if i ≤ l then e l - e (l + 1)
    else 0 := by
  rw [mul_sub, mul, mul]; split_ifs with h
  · rw [max_eq_right h, max_eq_right (by omega)]
  · rw [max_eq_left (by omega), max_eq_left (by omega), sub_self]
private theorem projection_difference_mul (i j : ℤ) :
    (e i - e (i + 1)) * (e j - e (j + 1)) = if i = j then e j - e (j + 1) else 0 := by
  rw [sub_mul, mul_idempotent_diff mul, mul_idempotent_diff mul]; by_cases h : i = j
  · subst h; simp
  · by_cases h' : i ≤ j
    · simp [h, h', show i + 1 ≤ j by omega]
    · simp [h, h', show ¬i + 1 ≤ j by omega]
private theorem successive_difference_mul_eq_zero (i : ℤ) : (e i - e (i + 1)) * e (i + 1) = 0 := by
  rw [sub_mul, mul, mul, max_eq_right (by omega), max_self, sub_self]
end Chain
private theorem exists_bounded_matrix_chain {A C : ℤ → M.Sub Unit} (hA : Antitone A) (hC : Monotone C)
    (h : ∀ i, IsCompl (A i) (C i)) : ∃ e : ℤ → M.toint_102.admissible_endomorphisms, (∀ i j, e i * e j = e (max i j)) ∧
      (∀ i, res_100 (e i) = A i) ∧ ∀ i, res_100 (1 - e i) = C i := by
  choose e idem h_arg_3848 imC using fun i => int_102.exists_complementary_projection (h i)
  refine ⟨e, fun i j => ?_, h_arg_3848, imC⟩; rcases le_total i j with hij | hij
  · rw [max_eq_right hij]
    exact (support_le_iff_idempotent_mul_eq (idem i)).1 ((h_arg_3848 j).trans_le ((hA hij).trans (h_arg_3848 i).ge))
  · rw [max_eq_left hij]
    have h1 := (support_le_iff_idempotent_mul_eq (f := 1 - e j) (IsIdempotentElem.one_sub (idem i))).1
      ((imC j).trans_le ((hC hij).trans (imC i).ge))
    have h2 : (1 - e i) * (1 - e j) = 1 - e j - e i + e i * e j := by noncomm_ring
    rw [h2] at h1
    calc e i * e j = (1 - e j - e i + e i * e j) - (1 - e j) + e i := by abel
      _ = e i := by rw [h1]; abel
private theorem range_le_sup_successive_differences {e : ℤ → M.toint_102.admissible_endomorphisms} (small : Tendsto (fun k => Fin_101.eta_100 (res_100 (e
    k))) atTop (𝓝 0))
    (i : ℤ) : res_100 (e i) ≤ ⨆ l ≥ i, res_100 (e l - e (l + 1)) := by
  refine Fin_101.le_of_eventually_le_sup_vanishing small ((eventually_ge_atTop i).mono fun k hk => ?_)
  induction k, hk using Int.leInduction with
  | base => exact le_sup_right
  | succ k hik ih =>
    have hk : res_100 (e k) ≤ res_100 (e k - e (k + 1)) ⊔ res_100 (e (k + 1)) := by
      simpa using lie_restriction_add_le_sup (e k - e (k + 1)) (e (k + 1))
    exact ih.trans (sup_le le_sup_left (hk.trans (sup_le_sup_right (le_iSup₂ (f := fun l (_ : l ≥
        i) => res_100 (e l - e (l + 1))) k hik) _)))
theorem antitone_rank_difference_bound {A C : ℤ → M.Sub Unit} (hA : Antitone A) (hC : Monotone C) (h : ∀ i,
    IsCompl (A i) (C i))
    (top : ⨆ i, A i = ⊤) (bot : ⨅ i, A i = ⊥)
    (sq : Summable fun i : ℤ => (i : ℝ) ^ 2 * (Fin_101.eta_100 (A i) - Fin_101.eta_100 (A (i + 1)))) :
    ∃ G : SquareSummableGrading M, (∀ i, G.finrank_le_sum_local_contributions i = A i) ∧ ∀ i, G.weight_lt_of_boundary_bound i = C i := by
  obtain ⟨e, mul, h_arg_3848, imC⟩ := exists_bounded_matrix_chain hA hC h
  have idem : ∀ i, e i * e i = e i := fun i => by rw [mul, max_self]
  have h_loc_15602 : ∀ i, (e i - e (i + 1)) * (e i - e (i + 1)) = e i - e (i + 1) := fun i =>
    (projection_difference_mul mul i i).trans (ite_eq_left rfl)
  have h_ne_97 : ∀ i j, i ≠ j → (e i - e (i + 1)) * (e j - e (j + 1)) = 0 := fun i j hij =>
    (projection_difference_mul mul i j).trans (ite_eq_right hij)
  have derivation_div_pow : ∀ i, Fin_101.eta_100 (res_100 (e i - e (i + 1))) = Fin_101.eta_100 (A i) - Fin_101.eta_100 (A (i + 1)) := fun i =>
      by
    have := Fin_101.rank_add_orthogonal_idempotents (h_loc_15602 i) (idem (i + 1)) (successive_difference_mul_eq_zero mul i)
      ((mul_idempotent_diff mul _ _).trans (ite_eq_right (by omega)))
    rw [sub_add_cancel] at this; rw [← h_arg_3848 i, ← h_arg_3848 (i + 1)]; simp only [Fin_101.exi_111] at this; unfold res_100
    linarith
  have small : Tendsto (fun k => Fin_101.eta_100 (res_100 (e k))) atTop (𝓝 0) := by
    simpa only [bot, Fin_101.val_eq_ratio_multiplier, Fin_101.bottom_weight_eq_zero, h_arg_3848] using CompleteValuedLattice.tendsto_val_iinf hA
  have le : ∀ i, A i ≤ ⨆ l ≥ i, res_100 (e l - e (l + 1)) := fun i =>
    (h_arg_3848 i).ge.trans (range_le_sup_successive_differences small i)
  let G : SquareSummableGrading M := ⟨fun i => e i - e (i + 1), h_loc_15602, h_ne_97,
    top_le_iff.1 (top.ge.trans (iSup_le fun i => (le i).trans (iSup₂_le fun l _ => le_iSup_of_le l
        le_rfl))),
    by simpa only [derivation_div_pow] using sq⟩
  have ge : ∀ i, G.finrank_le_sum_local_contributions i = A i := fun i => by
    refine le_antisymm (iSup₂_le fun l hl => ?_) (le i); rw [← h_arg_3848 i]
    exact (support_le_iff_idempotent_mul_eq (idem i)).2 ((mul_idempotent_diff mul i l).trans (ite_eq_left hl))
  refine ⟨G, ge, fun i => Fin_101.eq_of_le_of_rank_ge (iSup₂_le fun l hl => ?_) ?_⟩
  · rw [← imC i]; refine (support_le_iff_idempotent_mul_eq (IsIdempotentElem.one_sub (idem i))).2 ?_
    rw [sub_mul, one_mul, sub_eq_self]
    exact (mul_idempotent_diff mul i l).trans (ite_eq_right (by omega))
  · have h1 := Fin_101.add_of_is_compl (h i); have h2 := Fin_101.add_of_is_compl (G.is_compl_step_of_mass_zero i)
    rw [ge] at h2; linarith
end SquareSummableGrading
theorem exi_147 {n n' : M.F} (h : Mri_100.compatible_ring_filtrations n n') {δ : ℝ} (hδ : 0 < δ) : ∃ G : SquareSummableGrading M,
    (∀ i : ℤ, G.finrank_le_sum_local_contributions i = n.step (i * δ)) ∧ (∀ i : ℤ, n.exists_computable_theta_level {i * δ} = 0 → G.weight_lt_of_boundary_bound i = n'.step (-(i * δ)))
        ∧
      ∀ S, Mri_100.filtration_pair_compatible_1 n n' S → ∀ i, Stab (G.π i) S := by
  have mono : Monotone fun i : ℤ => (i : ℝ) * δ := fun i j hij =>
    mul_le_mul_of_nonneg_right (Int.cast_le.2 hij) hδ.le
  have top : ⨆ i : ℤ, n.step (i * δ) = ⊤ := by
    refine top_le_iff.1 (n.top.ge.trans (iSup_le fun a => le_iSup_of_le ⌊a / δ⌋ (n.anti ?_)))
    exact (le_div_iff₀ hδ).1 (Int.floor_le _)
  have bot : ⨅ i : ℤ, n.step (i * δ) = ⊥ := by
    refine le_bot_iff.1 ((le_iInf fun a => iInf_le_of_le ⌈a / δ⌉ (n.anti ?_)).trans n.bot.le)
    exact (div_le_iff₀ hδ).1 (Int.le_ceil _)
  obtain ⟨G, ge, lt⟩ := SquareSummableGrading.antitone_rank_difference_bound (A := fun i => n.step (i * δ))
    (C := fun i => ⨆ b ∈ Set.Ioi (-(i * δ)), n'.step b) (n.anti.comp_monotone mono)
    (fun i j hij => biSup_mono fun b hb => (neg_le_neg (mono hij)).trans_lt hb) (fun i =>
        h.is_compl_step_of_compatible _)
    top bot (n.summable_sq_step_difference hδ)
  refine ⟨G, ge, fun i hi => Fin_101.eq_of_le_of_rank_ge ?_ ?_, fun S hS => (G.subspace_eq_sup_complementary_intersections S).2 fun i
      => ?_⟩
  · exact (lt i).trans_le (iSup₂_le fun b hb => n'.anti (le_of_lt hb))
  · have h1 := Fin_101.add_of_is_compl (h.is_compl_step_of_mass_zero hi)
    have h2 := Fin_101.add_of_is_compl (G.is_compl_step_of_mass_zero i); rw [ge] at h2; linarith
  · rw [ge, lt]; exact h.compatible_subobject_step_decomposition hS _
end Ari_102.PrimeLocalAnalysis
