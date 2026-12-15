module

public import P.Core_M84332
import P.ExistsCommonHomogeneousDenominator_M56888
import P.EventuallyRepMkEq_M55535

@[expose] public section

open Filter Topology MeasureTheory
open scoped NNReal BigOperators
noncomputable section
namespace Ari_102.PrimeLocalAnalysis
open MetricCone Had_100

variable (p : ℕ) [Fact p.Prime]
abbrev finite_coordinate_space := ℕ →₀ ZMod p
abbrev CommonFormallyEtaleHypersurfaceChart := Module.Dual (ZMod p) (finite_coordinate_space p)
def e (n : ℕ) : finite_coordinate_space p := Finsupp.single n 1
def indexed_coordinate_functional (n : ℕ) : CommonFormallyEtaleHypersurfaceChart p := Finsupp.lapply n
theorem eventually_fix_basis_mul {g h : finite_coordinate_space p ≃ₗ[ZMod p] finite_coordinate_space p} (hg : ∀ᶠ n in atTop, g (e p n) = e p n)
    (hh : ∀ᶠ n in atTop, h (e p n) = e p n) : ∀ᶠ n in atTop, (g * h) (e p n) = e p n := by
  filter_upwards [hg, hh] with n h₁ h₂
  simp [LinearEquiv.mul_apply, h₁, h₂]
theorem eventually_fixed_by_inverse {g : finite_coordinate_space p ≃ₗ[ZMod p] finite_coordinate_space p} (hg : ∀ᶠ n in atTop, g (e p n) = e p n) :
    ∀ᶠ n in atTop, (g⁻¹) (e p n) = e p n := by
  filter_upwards [hg] with n h₁
  exact g.symm_apply_eq.2 h₁.symm
def residue_linear_subgroup : Subgroup (finite_coordinate_space p ≃ₗ[ZMod p] finite_coordinate_space p) where
  carrier := {g | ∀ᶠ n in atTop, g (e p n) = e p n}
  mul_mem' := eventually_fix_basis_mul p
  one_mem' := Eventually.of_forall fun _ => rfl
  inv_mem' := eventually_fixed_by_inverse p
def etale_chart_condition (φ : CommonFormallyEtaleHypersurfaceChart p) : Prop := φ ≠ 0 ∧ ∀ᶠ n in atTop, φ (e p n) = 0
variable {p}
abbrev chart_action_reindex (g : residue_linear_subgroup p) (φ : CommonFormallyEtaleHypersurfaceChart p) : CommonFormallyEtaleHypersurfaceChart p := φ ∘ₗ g.1.symm.toLinearMap
def projective_line_vector_1 : OnePoint (ZMod p) → finite_coordinate_space p
  | OnePoint.infty => e p 1
  | (s : ZMod p) => e p 0 + s • e p 1
def projective_functional : OnePoint (ZMod p) → CommonFormallyEtaleHypersurfaceChart p
  | OnePoint.infty => indexed_coordinate_functional p 0
  | (s : ZMod p) => s • indexed_coordinate_functional p 0 - indexed_coordinate_functional p 1

private theorem linear_map_ext_on_coordinates {M : Type*} [AddCommGroup M] [Module (ZMod p) M] {f g : finite_coordinate_space p →ₗ[ZMod p] M}
    (h : ∀ n, f (e p n) = g (e p n)) : f = g :=
  Finsupp.lhom_ext' fun n => LinearMap.ext_ring (h n)

private theorem residue_linear_subgroup.linear_map_ext_on_coordinates {g h : residue_linear_subgroup p} (H : ∀ n, g.1 (e p n) = h.1 (e p n)) : g = h :=
  Subtype.ext (LinearEquiv.toLinearMap_injective (Ari_102.PrimeLocalAnalysis.linear_map_ext_on_coordinates H))

private theorem coordinate_functional_apply (n : ℕ) (v : finite_coordinate_space p) : indexed_coordinate_functional p n v = v n := rfl

private theorem chart_action_reindex_apply (g : residue_linear_subgroup p) (φ : CommonFormallyEtaleHypersurfaceChart p) (v : finite_coordinate_space p) : chart_action_reindex g φ v = φ (g.1.symm v) := rfl

private theorem chart_reindex_eq_iff {g : residue_linear_subgroup p} {φ ψ : CommonFormallyEtaleHypersurfaceChart p} : chart_action_reindex g φ = ψ ↔ ∀ v, ψ (g.1 v) = φ v := by
  constructor
  · rintro rfl v
    rw [chart_action_reindex_apply, LinearEquiv.symm_apply_apply]
  · intro h
    refine LinearMap.ext fun v => ?_
    rw [chart_action_reindex_apply, ← h, LinearEquiv.apply_symm_apply]

private theorem chart_reindex_eq_of_basis {g : residue_linear_subgroup p} {φ ψ : CommonFormallyEtaleHypersurfaceChart p} (h : ∀ n, ψ (g.1 (e p n)) = φ (e p n)) :
    chart_action_reindex g φ = ψ :=
  chart_reindex_eq_iff.2 (LinearMap.congr_fun (linear_map_ext_on_coordinates (f := ψ ∘ₗ g.1.toLinearMap) (g := φ) h))

private theorem chart_action_mul (g h : residue_linear_subgroup p) (φ : CommonFormallyEtaleHypersurfaceChart p) : chart_action_reindex (g * h) φ = chart_action_reindex g (chart_action_reindex h φ) := rfl

private theorem eventually_zero (v : finite_coordinate_space p) : ∀ᶠ n in atTop, v n = 0 := by
  obtain ⟨N, hN⟩ := v.support.bddAbove
  filter_upwards [eventually_gt_atTop N] with n hn
  exact Finsupp.notMem_support_iff.1 fun h => (hN h).not_gt hn

theorem exponent_ne_zero_1 (n : ℕ) : e p n ≠ 0 := Finsupp.single_ne_zero.2 one_ne_zero
@[simp] theorem coordinate_functional_apply_basis (i j : ℕ) : indexed_coordinate_functional p i (e p j) = if i = j then 1 else 0 := by
  simp [indexed_coordinate_functional, e, Finsupp.single_apply, eq_comm]
theorem coordinate_functional_condition (n : ℕ) : etale_chart_condition p (indexed_coordinate_functional p n) := by
  refine ⟨fun h => by simpa using LinearMap.congr_fun h (e p n), ?_⟩
  filter_upwards [eventually_gt_atTop n] with m hm
  simp [hm.ne]
theorem etale_chart_condition.chart_action_reindex {φ : CommonFormallyEtaleHypersurfaceChart p} (h : etale_chart_condition p φ) (g : residue_linear_subgroup p) : etale_chart_condition p (chart_action_reindex g φ) := by
  refine ⟨fun h₀ => h.1 (LinearMap.ext fun v => (chart_reindex_eq_iff.1 h₀ v).symm), ?_⟩
  filter_upwards [h.2, eventually_fixed_by_inverse p g.2] with n h₁ h₂
  rw [chart_action_reindex_apply, show g.1.symm (e p n) = e p n from h₂, h₁]
theorem etale_chart_condition.smul {φ : CommonFormallyEtaleHypersurfaceChart p} (h : etale_chart_condition p φ) {c : ZMod p} (hc : c ≠ 0) : etale_chart_condition p (c • φ) := by
  refine ⟨smul_ne_zero hc h.1, ?_⟩
  filter_upwards [h.2] with n hn
  rw [LinearMap.smul_apply, hn, _root_.smul_zero]

private def coordinate_plane_map : (Fin 2 → ZMod p) →ₗ[ZMod p] finite_coordinate_space p :=
  (LinearMap.proj 1).smulRight (e p 0) + (LinearMap.proj 0).smulRight (e p 1)
private def coordinate_pair_projection : finite_coordinate_space p →ₗ[ZMod p] (Fin 2 → ZMod p) := LinearMap.pi ![indexed_coordinate_functional p 1, indexed_coordinate_functional p 0]

private theorem swap_coordinates_eq_sum (x : Fin 2 → ZMod p) : coordinate_plane_map x = x 1 • e p 0 + x 0 • e p 1 := rfl

private theorem residue_pair_left_inverse (x : Fin 2 → ZMod p) : coordinate_pair_projection (coordinate_plane_map x) = x := by
  ext i
  fin_cases i <;> simp [coordinate_pair_projection, swap_coordinates_eq_sum]

private theorem basis_projection_eq_zero {n : ℕ} (hn : 2 ≤ n) : coordinate_pair_projection (e p n) = 0 := by
  ext i
  fin_cases i <;> simp [coordinate_pair_projection] <;> omega

private theorem coordinate_pair_eq_zero {n : ℕ} (hn : 2 ≤ n) (x : Fin 2 → ZMod p) : indexed_coordinate_functional p n (coordinate_plane_map x) = 0 := by
  have h₀ : n ≠ 0 := by omega
  have h₁ : n ≠ 1 := by omega
  simp [swap_coordinates_eq_sum, h₀, h₁]

private theorem projective_line_vector_eq_rep (s : OnePoint (ZMod p)) : projective_line_vector_1 s = coordinate_plane_map (PairedGeneratorFrames.rep s) := by
  induction s using OnePoint.rec
  · change e p 1 = _
    simp [swap_coordinates_eq_sum]
  · rename_i s
    change e p 0 + s • e p 1 = _
    simp [swap_coordinates_eq_sum]

private theorem plucker_coordinates_of_representative (s : OnePoint (ZMod p)) (v : finite_coordinate_space p) :
    projective_functional s v = PairedGeneratorFrames.plucker_coordinates (PairedGeneratorFrames.rep s) (coordinate_pair_projection v) := by
  induction s using OnePoint.rec
  · change indexed_coordinate_functional p 0 v = _
    simp [coordinate_pair_projection, PairedGeneratorFrames.plucker_coordinates]
  · rename_i s
    change (s • indexed_coordinate_functional p 0 - indexed_coordinate_functional p 1) v = _
    simp [coordinate_pair_projection, PairedGeneratorFrames.plucker_coordinates]

private theorem projective_functional_eq_zero_iff {s t : OnePoint (ZMod p)} : projective_functional s (projective_line_vector_1 t) = 0 ↔ s = t := by
  rw [plucker_coordinates_of_representative, projective_line_vector_eq_rep, residue_pair_left_inverse, PairedGeneratorFrames.plucker_eq_zero_iff_eq]

private theorem exists_ne_one_point (s : OnePoint (ZMod p)) : ∃ t, t ≠ s := by
  induction s using OnePoint.rec
  · exact ⟨_, OnePoint.coe_ne_infty 0⟩
  · exact ⟨_, OnePoint.infty_ne_coe _⟩

theorem basis_add_smul_ne_zero (s : OnePoint (ZMod p)) : projective_line_vector_1 s ≠ 0 := by
  obtain ⟨t, ht⟩ := exists_ne_one_point s
  exact fun h => ht (projective_functional_eq_zero_iff.1 (by rw [h, map_zero]))
theorem projective_point_condition_2 (s : OnePoint (ZMod p)) : etale_chart_condition p (projective_functional s) := by
  obtain ⟨t, ht⟩ := exists_ne_one_point s
  refine ⟨fun h => ht (projective_functional_eq_zero_iff.1 (by rw [h, LinearMap.zero_apply])).symm, ?_⟩
  filter_upwards [eventually_ge_atTop 2] with n hn
  simp [plucker_coordinates_of_representative, basis_projection_eq_zero hn, PairedGeneratorFrames.plucker_coordinates]
theorem projective_pairing_eq_zero_iff {s t : OnePoint (ZMod p)} : projective_functional s (projective_line_vector_1 t) = 0 ↔ s = t := projective_functional_eq_zero_iff
theorem residue_linear_subgroup.eventually_fixed_coordinate_functional (g : residue_linear_subgroup p) : ∀ᶠ n in atTop, chart_action_reindex g (indexed_coordinate_functional p n) = indexed_coordinate_functional p n := by
  obtain ⟨N, hN⟩ := eventually_atTop.1 g.2
  have hsupp : ∀ᶠ n in atTop, ∀ i ∈ Finset.range N, g.1 (e p i) n = 0 :=
    (Finset.eventually_all _).2 fun i _ => eventually_zero _
  filter_upwards [hsupp, eventually_ge_atTop N] with n hn h_le_7275
  refine chart_reindex_eq_of_basis fun i => ?_
  rcases lt_or_ge i N with hi | hi
  · rw [coordinate_functional_apply, hn i (Finset.mem_range.2 hi), coordinate_functional_apply_basis, ite_eq_right (by omega)]
  · rw [hN i hi]

private theorem residue_linear_subgroup.exists_map_of_biorthogonal_families {n : ℕ} (v w : Fin n → finite_coordinate_space p) (φ ψ : Fin n → CommonFormallyEtaleHypersurfaceChart p)
    (hφ : ∀ i, etale_chart_condition p (φ i)) (hψ : ∀ i, etale_chart_condition p (ψ i))
    (h_loc_2569 : ∀ i j, φ i (v j) = if i = j then 1 else 0) (h_loc_17515 : ∀ i j, ψ i (w j) = if i = j then 1 else 0)
    (hφw : ∀ i j, φ i (w j) = 0) (h_loc_13641 : ∀ i j, ψ i (v j) = 0) :
    ∃ g : residue_linear_subgroup p, ∀ i, g.1 (v i) = w i ∧ Ari_102.PrimeLocalAnalysis.chart_action_reindex g (φ i) = ψ i := by
  obtain ⟨g, h₁, h₂, h₃⟩ := PairedGeneratorFrames.exists_map_of_biorthogonal_families v w φ ψ h_loc_2569 h_loc_17515 hφw h_loc_13641
  refine ⟨⟨g, ?_⟩, fun i => ⟨h₁ i, LinearMap.ext (h₂ i)⟩⟩
  have := (eventually_all.2 fun i => (hφ i).2).and (eventually_all.2 fun i => (hψ i).2)
  exact this.mono fun m hm => h₃ _ hm.1 hm.2

theorem residue_linear_subgroup.linear_independent_of_local_matrix {n : ℕ} (v : Fin n → finite_coordinate_space p) (φ : Fin n → CommonFormallyEtaleHypersurfaceChart p) (hφ : ∀ i, etale_chart_condition p (φ i))
    (h : ∀ i j, φ i (v j) = if i = j then 1 else 0) :
    ∃ g : residue_linear_subgroup p, ∀ i : Fin n, g.1 (e p i) = v i ∧ chart_action_reindex g (indexed_coordinate_functional p i) = φ i := by
  obtain ⟨N, hN⟩ := eventually_atTop.1 (((eventually_all.2 fun i => (hφ i).2).and
    (eventually_all.2 fun i => eventually_zero (v i))).and (eventually_ge_atTop n))
  have hnN : n ≤ N := (hN N le_rfl).2
  have h_le_8549 : ∀ i j : Fin n, indexed_coordinate_functional p (N + i) (e p (N + j)) = if i = j then 1 else 0 := fun i j => by
    simp [Fin.ext_iff]
  obtain ⟨g₁, hg₁⟩ := residue_linear_subgroup.exists_map_of_biorthogonal_families (fun i : Fin n => e p i) (fun i => e p (N + i))
    (fun i => indexed_coordinate_functional p i) (fun i => indexed_coordinate_functional p (N + i)) (fun i => coordinate_functional_condition _) (fun i => coordinate_functional_condition _)
    (fun i j => by simp [Fin.ext_iff]) h_le_8549
    (fun i j => by rw [coordinate_functional_apply_basis, ite_eq_right (by omega)]) (fun i j => by rw [coordinate_functional_apply_basis, ite_eq_right (by omega)])
  obtain ⟨g₂, hg₂⟩ := residue_linear_subgroup.exists_map_of_biorthogonal_families (fun i : Fin n => e p (N + i)) v (fun i => indexed_coordinate_functional p (N + i)) φ
    (fun i => coordinate_functional_condition _) hφ h_le_8549 h (fun i j => (hN _ (Nat.le_add_right N i)).1.2 j)
    (fun i j => (hN _ (Nat.le_add_right N j)).1.1 i)
  refine ⟨g₂ * g₁, fun i => ⟨?_, ?_⟩⟩
  · exact (congrArg g₂.1 (hg₁ i).1).trans (hg₂ i).1
  · rw [chart_action_mul, (hg₁ i).2, (hg₂ i).2]

private theorem exists_convergent_approximating_family (φ : CommonFormallyEtaleHypersurfaceChart p) (N : ℕ) : ∃ ψ : CommonFormallyEtaleHypersurfaceChart p, (∀ᶠ n in atTop, ψ (e p n) = 0) ∧
    ∀ v : finite_coordinate_space p, (∀ n ≥ N, v n = 0) → ψ v = φ v := by
  refine ⟨Finsupp.linearCombination (ZMod p) fun n => if n < N then φ (e p n) else 0, ?_, fun v wed_100 => ?_⟩
  · filter_upwards [eventually_ge_atTop N] with n hn
    simp [e, hn.not_gt]
  · have hφ : φ = Finsupp.linearCombination (ZMod p) fun n => φ (e p n) := linear_map_ext_on_coordinates fun n => by simp [e]
    rw [hφ, Finsupp.linearCombination_apply, Finsupp.linearCombination_apply]
    refine Finsupp.sum_congr fun n hn => ?_
    rw [ite_eq_left (lt_of_not_ge fun h => Finsupp.mem_support_iff.1 hn (wed_100 n h)), ← hφ]

theorem exists_separating_linear_forms {n : ℕ} (v : Fin n → finite_coordinate_space p) (wed_100 : LinearIndependent (ZMod p) v) :
    ∃ φ : Fin n → CommonFormallyEtaleHypersurfaceChart p, (∀ i, etale_chart_condition p (φ i)) ∧ ∀ i j, φ i (v j) = if i = j then 1 else 0 := by
  obtain ⟨φ, hφ⟩ := PairedGeneratorFrames.exists_common_homogeneous_denominator v wed_100
  obtain ⟨N, hN⟩ := eventually_atTop.1 (eventually_all.2 fun i => eventually_zero (v i))
  choose ψ hfin hψ using fun i => exists_convergent_approximating_family (φ i) N
  have h_loc_16134 : ∀ i j, ψ i (v j) = if i = j then 1 else 0 := fun i j =>
    (hψ i (v j) fun m hm => hN m hm j).trans (hφ i j)
  exact ⟨ψ, fun i => ⟨fun h => by simpa [h] using h_loc_16134 i i, hfin i⟩, h_loc_16134⟩
theorem exists_dual_vectors_of_linear_independent {n : ℕ} (φ : Fin n → CommonFormallyEtaleHypersurfaceChart p) (hφ : LinearIndependent (ZMod p) φ) :
    ∃ v : Fin n → finite_coordinate_space p, ∀ i j, φ i (v j) = if i = j then 1 else 0 := PairedGeneratorFrames.exists_dual_vectors_of_independent φ hφ
theorem residue_linear_subgroup.exists_projective_map_of_distinct_triples {s t u s' t' u' : OnePoint (ZMod p)} (h₁ : s ≠ t) (h₂ : s ≠ u) (h₃ : t ≠ u)
    (h₁' : s' ≠ t') (h₂' : s' ≠ u') (h₃' : t' ≠ u') :
    ∃ (g : residue_linear_subgroup p) (γ : Matrix.GeneralLinearGroup (Fin 2) (ZMod p)) (π : Equiv.Perm (OnePoint (ZMod p))),
      π s = s' ∧ π t = t' ∧ π u = u' ∧ (∀ c, π c = γ • c) ∧
      (∀ n ≥ 2, g.1 (e p n) = e p n ∧ chart_action_reindex g (indexed_coordinate_functional p n) = indexed_coordinate_functional p n) ∧
      ∀ c, (∃ r : ZMod p, r ≠ 0 ∧ g.1 (projective_line_vector_1 c) = r • projective_line_vector_1 (π c)) ∧
        ∃ r : ZMod p, r ≠ 0 ∧ chart_action_reindex g (projective_functional c) = r • projective_functional (π c) := by
  obtain ⟨γ, hs, ht, hu⟩ := PairedGeneratorFrames.exists_ordered_coprime_sum h₁ h₂ h₃ h₁' h₂' h₃'
  obtain ⟨ρ, hρ⟩ := PairedGeneratorFrames.exists_lift_linear_equiv_hom (residue_pair_left_inverse (p := p))
  let A := Matrix.GeneralLinearGroup.toLin γ |>.toLinearEquiv
  have hA : ∀ v, ρ A v = v + coordinate_plane_map (γ.val.mulVec (coordinate_pair_projection v) - coordinate_pair_projection v) := hρ A
  have hfix : ∀ n ≥ 2, ρ A (e p n) = e p n := fun n hn => by simp [hA, basis_projection_eq_zero hn]
  have hpr : ∀ v, coordinate_pair_projection (ρ A v) = γ.val.mulVec (coordinate_pair_projection v) := fun v => by
    rw [hA, map_add, residue_pair_left_inverse, add_sub_cancel]
  refine ⟨⟨ρ A, (eventually_ge_atTop 2).mono hfix⟩, γ, MulAction.toPerm γ, hs, ht, hu, fun c => rfl,
    fun n hn => ⟨hfix n hn, chart_reindex_eq_iff.2 fun v => ?_⟩, fun c => ?_⟩
  · change indexed_coordinate_functional p n (ρ A v) = _
    rw [hA, map_add, coordinate_pair_eq_zero hn, add_zero]
  obtain ⟨r, hr, hγ⟩ := PairedGeneratorFrames.exists_smul_projective_rep γ c
  have dif_105 : γ.val.det ≠ 0 := γ.det_ne_zero
  refine ⟨⟨r, hr, ?_⟩, r / γ.val.det, div_ne_zero hr dif_105, chart_reindex_eq_iff.2 fun v => ?_⟩
  · change ρ A (projective_line_vector_1 c) = r • projective_line_vector_1 (γ • c)
    rw [hA, projective_line_vector_eq_rep, projective_line_vector_eq_rep, residue_pair_left_inverse, map_sub, add_sub_cancel, hγ, _root_.map_smul]
  · change (r / γ.val.det) * projective_functional (γ • c) (ρ A v) = _
    have := PairedGeneratorFrames.plucker_coordinates_mul_vec γ.val (PairedGeneratorFrames.rep c) (coordinate_pair_projection v)
    rw [hγ, PairedGeneratorFrames.plucker_smul_left] at this
    rw [plucker_coordinates_of_representative, plucker_coordinates_of_representative, hpr, div_mul_eq_mul_div, this, mul_div_cancel_left₀ _ dif_105]

theorem dom_congr_mem_residue_group (σ : Equiv.Perm ℕ) (h : ∀ᶠ n in atTop, σ n = n) :
    Finsupp.domLCongr (M := ZMod p) (R := ZMod p) σ ∈ residue_linear_subgroup p := by
  filter_upwards [h] with n hn
  simp [e, hn]
def residue_action_of_fin_perm (σ : Equiv.Perm ℕ) (h : ∀ᶠ n in atTop, σ n = n) : residue_linear_subgroup p := ⟨_, dom_congr_mem_residue_group σ h⟩
theorem eventually_swap_eq (i j : ℕ) : ∀ᶠ n in atTop, Equiv.swap i j n = n := by
  filter_upwards [eventually_gt_atTop i, eventually_gt_atTop j] with n hi hj
  exact Equiv.swap_apply_of_ne_of_ne hi.ne' hj.ne'
def residue_elementary_transform (p : ℕ) [Fact p.Prime] (i j : ℕ) : residue_linear_subgroup p := residue_action_of_fin_perm (Equiv.swap i j) (eventually_swap_eq i j)
@[simp] theorem measure_relation_eq (σ h n) : (residue_action_of_fin_perm (p := p) σ h).1 (e p n) = e p (σ n) := by
  simp [residue_action_of_fin_perm, e]
@[simp] theorem chart_action_perm (σ h n) : chart_action_reindex (residue_action_of_fin_perm (p := p) σ h) (indexed_coordinate_functional p n) = indexed_coordinate_functional p (σ n) :=
  chart_reindex_eq_of_basis fun m => by simp

def rescale_invariant_form (ι : ℕ ↪ ℕ) : finite_coordinate_space p →ₗ[ZMod p] finite_coordinate_space p := Finsupp.lmapDomain _ _ ι
def chart_condition_reindex (ι : ℕ ↪ ℕ) (φ : CommonFormallyEtaleHypersurfaceChart p) : CommonFormallyEtaleHypersurfaceChart p := φ ∘ₗ Finsupp.lcomapDomain ι ι.injective
def subsequence_embedding : ℕ ↪ ℕ := ⟨Nat.succ, Nat.succ_injective⟩
@[simp] theorem subsequence_embedding_eq_succ (n : ℕ) : subsequence_embedding n = n + 1 := rfl
private def coordinate_reindex_1 (ι : ℕ ↪ ℕ) : finite_coordinate_space p →ₗ[ZMod p] finite_coordinate_space p := Finsupp.lcomapDomain ι ι.injective

private theorem descend_apply (ι : ℕ ↪ ℕ) (v : finite_coordinate_space p) (n : ℕ) : coordinate_reindex_1 ι v n = v (ι n) := rfl

private theorem up_add_glue_neg_eq_self (ι : ℕ ↪ ℕ) (v : finite_coordinate_space p) : coordinate_reindex_1 ι (rescale_invariant_form ι v) = v :=
  Finsupp.ext fun n => Finsupp.mapDomain_apply_of_injective ι.injective v n

private theorem restrict_basis_outside_range (ι : ℕ ↪ ℕ) {n : ℕ} (h : n ∉ Set.range ι) : coordinate_reindex_1 ι (e p n) = 0 :=
  Finsupp.ext fun m => Finsupp.single_eq_of_ne fun hm => h ⟨m, hm⟩

private theorem chart_reindex_apply (ι : ℕ ↪ ℕ) (φ : CommonFormallyEtaleHypersurfaceChart p) (v : finite_coordinate_space p) : chart_condition_reindex ι φ v = φ (coordinate_reindex_1 ι v) := rfl

private theorem chart_reindex_zero_off_range (ι : ℕ ↪ ℕ) (φ : CommonFormallyEtaleHypersurfaceChart p) {n : ℕ} (h : n ∉ Set.range ι) : chart_condition_reindex ι φ (e p n) = 0 := by
  rw [chart_reindex_apply, restrict_basis_outside_range ι h, map_zero]

private theorem coordinate_rescale_eq_zero_1 (ι : ℕ ↪ ℕ) {n : ℕ} (h : n ∉ Set.range ι) (v : finite_coordinate_space p) : indexed_coordinate_functional p n (rescale_invariant_form ι v) = 0 :=
  Finsupp.mapDomain_of_notMem_range v n h

private theorem eventually_of_embedding_and_complement (ι : ℕ ↪ ℕ) {P : ℕ → Prop} (h : ∀ᶠ n in atTop, P (ι n))
    (h' : ∀ n ∉ Set.range ι, P n) : ∀ᶠ n in atTop, P n := by
  rw [← Nat.cofinite_eq_atTop, eventually_cofinite] at h ⊢
  refine (h.image ι).subset fun n hn => ?_
  obtain ⟨m, rfl⟩ : n ∈ Set.range ι := by_contra fun hr => hn (h' n hr)
  exact ⟨m, hn, rfl⟩

@[simp] theorem reindex_basis (ι : ℕ ↪ ℕ) (n) : rescale_invariant_form ι (e p n) = e p (ι n) := Finsupp.mapDomain_single
@[simp] theorem reindex_coordinate_functional (ι : ℕ ↪ ℕ) (n) : chart_condition_reindex ι (indexed_coordinate_functional p n) = indexed_coordinate_functional p (ι n) :=
  LinearMap.ext fun v => descend_apply ι v n
@[simp] theorem reindex_chart_apply (ι : ℕ ↪ ℕ) (φ : CommonFormallyEtaleHypersurfaceChart p) (v) : chart_condition_reindex ι φ (rescale_invariant_form ι v) = φ v := by
  rw [chart_reindex_apply, up_add_glue_neg_eq_self]
theorem up_injective_1 (ι : ℕ ↪ ℕ) : Function.Injective (rescale_invariant_form (p := p) ι) :=
  Function.LeftInverse.injective (up_add_glue_neg_eq_self ι)
theorem etale_chart_condition.chart_condition_reindex {φ : CommonFormallyEtaleHypersurfaceChart p} (h : etale_chart_condition p φ) (ι : ℕ ↪ ℕ) : etale_chart_condition p (chart_condition_reindex ι φ) := by
  refine ⟨fun h₀ => h.1 (LinearMap.ext fun v => ?_), eventually_of_embedding_and_complement ι ?_ fun n hn => chart_reindex_zero_off_range ι φ hn⟩
  · rw [← reindex_chart_apply ι φ v, h₀, LinearMap.zero_apply, LinearMap.zero_apply]
  · filter_upwards [h.2] with n hn
    rw [← reindex_basis, reindex_chart_apply, hn]
theorem exists_action_fixing_complement (ι : ℕ ↪ ℕ) : ∃ ρ : residue_linear_subgroup p →* residue_linear_subgroup p, ∀ g,
    (∀ v, (ρ g).1 (rescale_invariant_form ι v) = rescale_invariant_form ι (g.1 v)) ∧ ∀ n ∉ Set.range ι, (ρ g).1 (e p n) = e p n := by
  obtain ⟨ρ, hρ⟩ := PairedGeneratorFrames.exists_lift_linear_equiv_hom (up_add_glue_neg_eq_self (p := p) ι)
  have height_linear_forms_le : ∀ g v, ρ g (rescale_invariant_form ι v) = rescale_invariant_form ι (g v) := fun g v => by
    rw [hρ, up_add_glue_neg_eq_self, map_sub, add_sub_cancel]
  have hout : ∀ g, ∀ n ∉ Set.range ι, ρ g (e p n) = e p n := fun g n hn => by
    simp [hρ, restrict_basis_outside_range ι hn]
  have hmem : ∀ g : residue_linear_subgroup p, ρ g.1 ∈ residue_linear_subgroup p := fun g => by
    refine eventually_of_embedding_and_complement ι (P := fun n => ρ g.1 (e p n) = e p n) ?_ (hout g.1)
    filter_upwards [g.2] with n hn
    rw [← reindex_basis, height_linear_forms_le, hn]
  exact ⟨(ρ.comp (residue_linear_subgroup p).subtype).codRestrict _ hmem, fun g => ⟨height_linear_forms_le g.1, hout g.1⟩⟩
def exists_reindex_transcendence_basis (p : ℕ) [Fact p.Prime] (ι : ℕ ↪ ℕ) : residue_linear_subgroup p →* residue_linear_subgroup p := (exists_action_fixing_complement ι).choose
theorem reindex_apply_rescale (ι : ℕ ↪ ℕ) (g : residue_linear_subgroup p) (v) : (exists_reindex_transcendence_basis p ι g).1 (rescale_invariant_form ι v) = rescale_invariant_form ι (g.1 v) :=
  ((exists_action_fixing_complement ι).choose_spec g).1 v
theorem reindex_fixes_basis_outside_range (ι : ℕ ↪ ℕ) (g : residue_linear_subgroup p) {n} (h : n ∉ Set.range ι) : (exists_reindex_transcendence_basis p ι g).1 (e p n) = e p n :=
  ((exists_action_fixing_complement ι).choose_spec g).2 n h
theorem chart_action_reindex_comm (ι : ℕ ↪ ℕ) (g : residue_linear_subgroup p) (φ) : chart_action_reindex (exists_reindex_transcendence_basis p ι g) (chart_condition_reindex ι φ) = chart_condition_reindex ι (chart_action_reindex g φ) := by
  refine chart_reindex_eq_of_basis fun n => ?_
  by_cases h : n ∈ Set.range ι
  · obtain ⟨m, rfl⟩ := h
    rw [← reindex_basis, reindex_apply_rescale, reindex_chart_apply, reindex_chart_apply, chart_action_reindex_apply, LinearEquiv.symm_apply_apply]
  · rw [reindex_fixes_basis_outside_range ι g h, chart_reindex_zero_off_range ι _ h, chart_reindex_zero_off_range ι _ h]
theorem reindex_fixes_coordinate_outside_range (ι : ℕ ↪ ℕ) (g : residue_linear_subgroup p) {n} (h : n ∉ Set.range ι) :
    chart_action_reindex (exists_reindex_transcendence_basis p ι g) (indexed_coordinate_functional p n) = indexed_coordinate_functional p n := by
  refine chart_reindex_eq_of_basis fun m => ?_
  by_cases hm : m ∈ Set.range ι
  · obtain ⟨m, rfl⟩ := hm
    rw [← reindex_basis, reindex_apply_rescale, coordinate_rescale_eq_zero_1 ι h, coordinate_rescale_eq_zero_1 ι h]
  · rw [reindex_fixes_basis_outside_range ι g hm]
private theorem reindex_basis_unique {ι : ℕ ↪ ℕ} {g h : residue_linear_subgroup p} (h₁ : ∀ n, h.1 (e p (ι n)) = rescale_invariant_form ι (g.1 (e p n)))
    (h₂ : ∀ n ∉ Set.range ι, h.1 (e p n) = e p n) : exists_reindex_transcendence_basis p ι g = h := by
  refine residue_linear_subgroup.linear_map_ext_on_coordinates fun n => ?_
  by_cases hn : n ∈ Set.range ι
  · obtain ⟨m, rfl⟩ := hn
    rw [h₁, ← reindex_basis, reindex_apply_rescale]
  · rw [h₂ n hn, reindex_fixes_basis_outside_range ι g hn]
theorem reindex_elementary_transform (ι : ℕ ↪ ℕ) (i j) : exists_reindex_transcendence_basis p ι (residue_elementary_transform p i j) = residue_elementary_transform p (ι i) (ι j) := by
  refine reindex_basis_unique (fun n => ?_) fun n hn => ?_
  · rw [residue_elementary_transform, residue_elementary_transform, measure_relation_eq, measure_relation_eq, reindex_basis, ι.injective.swap_apply]
  · rw [residue_elementary_transform, measure_relation_eq, Equiv.swap_apply_of_ne_of_ne (fun h => hn ⟨i, h.symm⟩) fun h => hn ⟨j, h.symm⟩]

private theorem not_mem_range_embedding_iff {n : ℕ} : n ∉ Set.range subsequence_embedding ↔ n = 0 := by
  cases n <;> simp

private theorem extend_restrict_eq_self {v : finite_coordinate_space p} (h : indexed_coordinate_functional p 0 v = 0) : rescale_invariant_form subsequence_embedding (coordinate_reindex_1 subsequence_embedding v) = v := by
  ext n
  cases n with
  | zero => exact (coordinate_rescale_eq_zero_1 subsequence_embedding (not_mem_range_embedding_iff.2 rfl) _).trans h.symm
  | succ n => exact DFunLike.congr_fun (up_add_glue_neg_eq_self subsequence_embedding (coordinate_reindex_1 subsequence_embedding v)) n

theorem exists_residue_action_lift (g : residue_linear_subgroup p) (h : g.1 (e p 0) = e p 0) (h' : chart_action_reindex g (indexed_coordinate_functional p 0) = indexed_coordinate_functional p 0) :
    ∃ g', exists_reindex_transcendence_basis p subsequence_embedding g' = g := by
  have h0 : ∀ v, indexed_coordinate_functional p 0 (rescale_invariant_form subsequence_embedding v) = 0 := coordinate_rescale_eq_zero_1 subsequence_embedding (not_mem_range_embedding_iff.2 rfl)
  have hg : ∀ v, rescale_invariant_form subsequence_embedding (coordinate_reindex_1 subsequence_embedding (g.1 (rescale_invariant_form subsequence_embedding v))) = g.1 (rescale_invariant_form subsequence_embedding v) := fun v =>
    extend_restrict_eq_self ((chart_reindex_eq_iff.1 h' _).trans (h0 v))
  have hg' : ∀ v, rescale_invariant_form subsequence_embedding (coordinate_reindex_1 subsequence_embedding (g.1.symm (rescale_invariant_form subsequence_embedding v))) = g.1.symm (rescale_invariant_form subsequence_embedding v) := fun v =>
    extend_restrict_eq_self ((LinearMap.congr_fun h' _).trans (h0 v))
  let A : finite_coordinate_space p ≃ₗ[ZMod p] finite_coordinate_space p := LinearEquiv.ofLinearMap (coordinate_reindex_1 subsequence_embedding ∘ₗ g.1.toLinearMap ∘ₗ rescale_invariant_form subsequence_embedding)
    (coordinate_reindex_1 subsequence_embedding ∘ₗ g.1.symm.toLinearMap ∘ₗ rescale_invariant_form subsequence_embedding)
    (LinearMap.ext fun v => by simp [hg', up_add_glue_neg_eq_self]) (LinearMap.ext fun v => by simp [hg, up_add_glue_neg_eq_self])
  have hA : ∀ v, rescale_invariant_form subsequence_embedding (A v) = g.1 (rescale_invariant_form subsequence_embedding v) := hg
  refine ⟨⟨A, ?_⟩, reindex_basis_unique (fun n => ?_) fun n hn => ?_⟩
  · filter_upwards [(tendsto_add_atTop_nat 1).eventually g.2] with n hn
    exact up_injective_1 subsequence_embedding (by rw [hA, reindex_basis, subsequence_embedding_eq_succ, hn])
  · rw [← reindex_basis, ← hA]
  · rw [not_mem_range_embedding_iff.1 hn, h]

private theorem exists_perm_of_card_eq (ι : ℕ ↪ ℕ) (n : ℕ) :
    ∃ σ : Equiv.Perm ℕ, (∀ᶠ m in atTop, σ m = m) ∧ ∀ i < n, σ i = ι i := by
  induction n with
  | zero => exact ⟨1, Eventually.of_forall fun _ => rfl, fun i hi => absurd hi i.not_lt_zero⟩
  | succ n ih =>
    obtain ⟨σ, hfin, hσ⟩ := ih
    refine ⟨Equiv.swap (σ n) (ι n) * σ, ?_, fun i hi => ?_⟩
    · filter_upwards [hfin, eventually_swap_eq (σ n) (ι n)] with m h₁ h₂
      rw [Equiv.Perm.mul_apply, h₁, h₂]
    · rw [Equiv.Perm.mul_apply]
      rcases (Nat.lt_succ_iff.1 hi).eq_or_lt with rfl | hlt
      · exact Equiv.swap_apply_left _ _
      · rw [Equiv.swap_apply_of_ne_of_ne (σ.injective.ne hlt.ne) (hσ i hlt ▸ ι.injective.ne hlt.ne), hσ i hlt]

private theorem tail_image_outside_range_or_in_tail {ι : ℕ ↪ ℕ} {n : ℕ} {σ : Equiv.Perm ℕ} (hσ : ∀ i < n, σ i = ι i) {k : ℕ} (hk : n ≤ k) :
    σ k ∉ Set.range ι ∨ ∃ j ≥ n, σ k = ι j := by
  by_cases h : σ k ∈ Set.range ι
  · obtain ⟨j, hj⟩ := h
    refine Or.inr ⟨j, le_of_not_gt fun hjn => ?_, hj.symm⟩
    have := σ.injective ((hσ j hjn).trans hj)
    omega
  · exact Or.inl h

private theorem perm_action_eq_extend_on_support {ι : ℕ ↪ ℕ} {n : ℕ} {σ : Equiv.Perm ℕ} (hfin) (hσ : ∀ i < n, σ i = ι i) {v : finite_coordinate_space p}
    (wed_100 : ∀ m ≥ n, v m = 0) : (residue_action_of_fin_perm σ hfin).1 v = rescale_invariant_form ι v := by
  have h : (residue_action_of_fin_perm (p := p) σ hfin).1.toLinearMap = Finsupp.lmapDomain _ _ σ :=
    linear_map_ext_on_coordinates fun m => (measure_relation_eq σ hfin m).trans Finsupp.mapDomain_single.symm
  refine (LinearMap.congr_fun h v).trans (Finsupp.mapDomain_congr fun m hm => hσ m ?_)
  exact lt_of_not_ge fun hnm => Finsupp.mem_support_iff.1 hm (wed_100 m hnm)

theorem witt_matrix_estimate (ι : ℕ ↪ ℕ) : ∃ c : ℕ → residue_linear_subgroup p, (∀ v, ∀ᶠ n in atTop, (c n).1 v = rescale_invariant_form ι v) ∧
    (∀ φ, etale_chart_condition p φ → ∀ᶠ n in atTop, chart_action_reindex (c n) φ = chart_condition_reindex ι φ) ∧
    (∀ g, ∀ᶠ n in atTop, c n * g * (c n)⁻¹ = exists_reindex_transcendence_basis p ι g) ∧
    ∀ m ∉ Set.range ι, ∃ f : ℕ → ℕ, Tendsto f atTop atTop ∧
      ∀ n, (c n).1 (e p (f n)) = e p m ∧ chart_action_reindex (c n) (indexed_coordinate_functional p (f n)) = indexed_coordinate_functional p m := by
  choose σ hfin hσ using exists_perm_of_card_eq ι
  refine ⟨fun n => residue_action_of_fin_perm (σ n) (hfin n), fun v => ?_, fun φ hφ => ?_, fun g => ?_, fun m hm => ?_⟩
  · filter_upwards [eventually_forall_ge_atTop.2 (eventually_zero v)] with n hn
    exact perm_action_eq_extend_on_support (hfin n) (hσ n) hn
  · filter_upwards [eventually_forall_ge_atTop.2 hφ.2] with n hn
    refine chart_reindex_eq_of_basis fun k => ?_
    rw [measure_relation_eq]
    rcases lt_or_ge k n with hk | hk
    · rw [hσ n k hk, ← reindex_basis, reindex_chart_apply]
    rcases tail_image_outside_range_or_in_tail (hσ n) hk with h | ⟨j, hj, h⟩
    · rw [chart_reindex_zero_off_range ι φ h, hn k hk]
    · rw [h, ← reindex_basis, reindex_chart_apply, hn k hk, hn j hj]
  · obtain ⟨N, hN⟩ := eventually_atTop.1 g.2
    have hsupp : ∀ᶠ n in atTop, ∀ i ∈ Finset.range N, ∀ m ≥ n, g.1 (e p i) m = 0 :=
      (Finset.eventually_all _).2 fun i _ => eventually_forall_ge_atTop.2 (eventually_zero _)
    filter_upwards [hsupp, eventually_ge_atTop N] with n hn h_le_7275
    rw [mul_inv_eq_iff_eq_mul]
    refine residue_linear_subgroup.linear_map_ext_on_coordinates fun k => ?_
    change (residue_action_of_fin_perm (σ n) (hfin n)).1 (g.1 (e p k)) = (exists_reindex_transcendence_basis p ι g).1 ((residue_action_of_fin_perm (σ n) (hfin n)).1 (e p k))
    rw [measure_relation_eq]
    rcases lt_or_ge k n with hk | hk
    · rw [hσ n k hk, ← reindex_basis, reindex_apply_rescale]
      rcases lt_or_ge k N with h_loc_21313 | h_loc_21313
      · exact perm_action_eq_extend_on_support (hfin n) (hσ n) (hn k (Finset.mem_range.2 h_loc_21313))
      · rw [hN k h_loc_21313, measure_relation_eq, reindex_basis, hσ n k hk]
    rw [hN k (h_le_7275.trans hk), measure_relation_eq]
    rcases tail_image_outside_range_or_in_tail (hσ n) hk with h | ⟨j, hj, h⟩
    · rw [reindex_fixes_basis_outside_range ι g h]
    · rw [h, ← reindex_basis, reindex_apply_rescale, hN j (h_le_7275.trans hj)]
  · refine ⟨fun n => (σ n).symm m, tendsto_atTop_mono (fun n => ?_) tendsto_id, fun n => by simp⟩
    exact le_of_not_gt fun h => hm ⟨_, (hσ n _ h).symm.trans ((σ n).apply_symm_apply m)⟩

def chart_of_coordinates (u : finite_coordinate_space p) : CommonFormallyEtaleHypersurfaceChart p := Finsupp.linearCombination (ZMod p) u

private theorem pairing_basis_1 (u : finite_coordinate_space p) (n : ℕ) : chart_of_coordinates u (e p n) = u n := by simp [chart_of_coordinates, e]

private theorem chart_of_coordinates_injective : Function.Injective (chart_of_coordinates (p := p)) := fun u v h =>
  Finsupp.ext fun n => by rw [← pairing_basis_1, h, pairing_basis_1]

private theorem chart_of_coordinates_zero : chart_of_coordinates (0 : finite_coordinate_space p) = 0 := linear_map_ext_on_coordinates fun n => pairing_basis_1 0 n

private theorem exists_chart_of_eventually_zero {φ : CommonFormallyEtaleHypersurfaceChart p} (h : ∀ᶠ n in atTop, φ (e p n) = 0) : ∃ u, chart_of_coordinates u = φ := by
  rw [← Nat.cofinite_eq_atTop, eventually_cofinite] at h
  exact ⟨Finsupp.ofSupportFinite (fun n => φ (e p n)) h, linear_map_ext_on_coordinates fun n => pairing_basis_1 _ n⟩

theorem exists_coordinates_of_chart (φ : CommonFormallyEtaleHypersurfaceChart p) : ∃ u : finite_coordinate_space p, etale_chart_condition p φ → chart_of_coordinates u = φ := by
  by_cases h : etale_chart_condition p φ
  · exact (exists_chart_of_eventually_zero h.2).imp fun u hu _ => hu
  · exact ⟨0, fun h' => absurd h' h⟩
def chart_coordinate_1 (φ : CommonFormallyEtaleHypersurfaceChart p) : finite_coordinate_space p := (exists_coordinates_of_chart φ).choose
theorem chart_of_coordinates_inverse {φ : CommonFormallyEtaleHypersurfaceChart p} (h : etale_chart_condition p φ) : chart_of_coordinates (chart_coordinate_1 φ) = φ := (exists_coordinates_of_chart φ).choose_spec h
theorem etale_chart_of_ne_zero {u : finite_coordinate_space p} (h : u ≠ 0) : etale_chart_condition p (chart_of_coordinates u) :=
  ⟨fun h₀ => h (chart_of_coordinates_injective (h₀.trans chart_of_coordinates_zero.symm)),
    (eventually_zero u).mono fun n hn => (pairing_basis_1 u n).trans hn⟩
theorem chart_coordinate_of_coordinates {u : finite_coordinate_space p} (h : u ≠ 0) : chart_coordinate_1 (chart_of_coordinates u) = u :=
  chart_of_coordinates_injective (chart_of_coordinates_inverse (etale_chart_of_ne_zero h))
theorem chart_coordinate_ne_zero_1 {φ : CommonFormallyEtaleHypersurfaceChart p} (h : etale_chart_condition p φ) : chart_coordinate_1 φ ≠ 0 := fun h₀ =>
  h.1 (by rw [← chart_of_coordinates_inverse h, h₀, chart_of_coordinates_zero])
theorem chart_of_coordinates_add (u v : finite_coordinate_space p) : chart_of_coordinates (u + v) = chart_of_coordinates u + chart_of_coordinates v :=
  linear_map_ext_on_coordinates fun n => by simp [pairing_basis_1]
theorem chart_smul (c : ZMod p) (u : finite_coordinate_space p) : chart_of_coordinates (c • u) = c • chart_of_coordinates u :=
  linear_map_ext_on_coordinates fun n => by simp [pairing_basis_1]
@[simp] theorem basis_eq_coordinate_functional (n) : chart_of_coordinates (e p n) = indexed_coordinate_functional p n :=
  linear_map_ext_on_coordinates fun m => by rw [pairing_basis_1, ← coordinate_functional_apply, coordinate_functional_apply_basis, coordinate_functional_apply_basis, if_congr eq_comm rfl rfl]

private def coordinate_chart_map : finite_coordinate_space p →ₗ[ZMod p] CommonFormallyEtaleHypersurfaceChart p where
  toFun := chart_of_coordinates
  map_add' := chart_of_coordinates_add
  map_smul' := chart_smul

theorem chart_of_coordinates_comm (u v : finite_coordinate_space p) : chart_of_coordinates u v = chart_of_coordinates v u := by
  have h : coordinate_chart_map.flip v = chart_of_coordinates v := linear_map_ext_on_coordinates fun n => by
    change chart_of_coordinates (e p n) v = _
    rw [basis_eq_coordinate_functional, pairing_basis_1, coordinate_functional_apply]
  exact LinearMap.congr_fun h u
@[simp] theorem coordinate_functional_eq_basis (n) : chart_coordinate_1 (indexed_coordinate_functional p n) = e p n := by
  rw [← basis_eq_coordinate_functional, chart_coordinate_of_coordinates (exponent_ne_zero_1 n)]
theorem chart_reindex (ι : ℕ ↪ ℕ) (u : finite_coordinate_space p) : chart_of_coordinates (rescale_invariant_form ι u) = chart_condition_reindex ι (chart_of_coordinates u) := by
  refine linear_map_ext_on_coordinates fun n => ?_
  by_cases h : n ∈ Set.range ι
  · obtain ⟨m, rfl⟩ := h
    rw [pairing_basis_1, ← descend_apply, up_add_glue_neg_eq_self, ← reindex_basis, reindex_chart_apply, pairing_basis_1]
  · rw [pairing_basis_1, chart_reindex_zero_off_range ι _ h, ← coordinate_functional_apply, coordinate_rescale_eq_zero_1 ι h]

private theorem exists_linear_chart_action (g : residue_linear_subgroup p) :
    ∃ T : finite_coordinate_space p →ₗ[ZMod p] finite_coordinate_space p, ∀ v, chart_of_coordinates (T v) = chart_action_reindex g (chart_of_coordinates v) := by
  choose t ht using fun n => exists_chart_of_eventually_zero ((coordinate_functional_condition (p := p) n).chart_action_reindex g).2
  have h : coordinate_chart_map ∘ₗ Finsupp.linearCombination (ZMod p) t = g.1.symm.dualMap.toLinearMap ∘ₗ coordinate_chart_map :=
    linear_map_ext_on_coordinates fun n => by
      change chart_of_coordinates (Finsupp.linearCombination (ZMod p) t (e p n)) = chart_action_reindex g (chart_of_coordinates (e p n))
      rw [basis_eq_coordinate_functional, ← ht, e, Finsupp.linearCombination_single, _root_.one_smul]
  exact ⟨_, LinearMap.congr_fun h⟩

theorem exists_nonnegative_prime_weights : ∃ τ : residue_linear_subgroup p →* residue_linear_subgroup p, ∀ g u, chart_action_reindex (τ g) (chart_of_coordinates u) = chart_of_coordinates (g.1 u) := by
  choose T hT using exists_linear_chart_action (p := p)
  have hmul : ∀ g h v, T (g * h) v = T g (T h v) := fun g h v =>
    chart_of_coordinates_injective (by rw [hT, hT, hT, chart_action_mul])
  have bounded_field_representation_one : ∀ v, T 1 v = v := fun v => chart_of_coordinates_injective (hT 1 v)
  let E : residue_linear_subgroup p → (finite_coordinate_space p ≃ₗ[ZMod p] finite_coordinate_space p) := fun g => LinearEquiv.ofLinearMap (T g) (T g⁻¹)
    (LinearMap.ext fun v => (hmul _ _ v).symm.trans (by rw [mul_inv_cancel]; exact bounded_field_representation_one v))
    (LinearMap.ext fun v => (hmul _ _ v).symm.trans (by rw [inv_mul_cancel]; exact bounded_field_representation_one v))
  have hmem : ∀ g, E g ∈ residue_linear_subgroup p := fun g => by
    filter_upwards [residue_linear_subgroup.eventually_fixed_coordinate_functional g] with n hn
    exact chart_of_coordinates_injective ((hT g _).trans (by rw [basis_eq_coordinate_functional, hn]))
  refine ⟨MonoidHom.mk' (fun g => ⟨E g, hmem g⟩) fun g h => Subtype.ext (LinearEquiv.ext (hmul g h)),
    fun g u => chart_reindex_eq_iff.2 fun v => ?_⟩
  change chart_of_coordinates (g.1 u) (T g v) = chart_of_coordinates u v
  rw [chart_of_coordinates_comm, hT, chart_action_reindex_apply, LinearEquiv.symm_apply_apply, chart_of_coordinates_comm]
def local_component_lifting (p : ℕ) [Fact p.Prime] : residue_linear_subgroup p →* residue_linear_subgroup p := exists_nonnegative_prime_weights.choose
theorem chart_of_coordinates_equivariant (g : residue_linear_subgroup p) (u) : chart_action_reindex (local_component_lifting p g) (chart_of_coordinates u) = chart_of_coordinates (g.1 u) := exists_nonnegative_prime_weights.choose_spec g u

private theorem chart_of_coordinates_action (g : residue_linear_subgroup p) (v : finite_coordinate_space p) : chart_of_coordinates ((local_component_lifting p g).1 v) = chart_action_reindex g (chart_of_coordinates v) := by
  refine (chart_reindex_eq_iff.2 fun u => ?_).symm
  rw [chart_of_coordinates_comm, chart_reindex_eq_iff.1 (chart_of_coordinates_equivariant g u), chart_of_coordinates_comm]

private theorem local_component_eq_to_real {g h : residue_linear_subgroup p} (H : ∀ n, chart_action_reindex g (indexed_coordinate_functional p n) = chart_of_coordinates (h.1 (e p n))) : local_component_lifting p g = h :=
  residue_linear_subgroup.linear_map_ext_on_coordinates fun n => chart_of_coordinates_injective (by rw [chart_of_coordinates_action, basis_eq_coordinate_functional, H])

theorem conjugate_matrix_action_involutive (g : residue_linear_subgroup p) : local_component_lifting p (local_component_lifting p g) = g := local_component_eq_to_real fun n => by rw [← basis_eq_coordinate_functional, chart_of_coordinates_equivariant]
theorem chart_coordinate_action (g : residue_linear_subgroup p) {φ} (h : etale_chart_condition p φ) : (local_component_lifting p g).1 (chart_coordinate_1 φ) = chart_coordinate_1 (chart_action_reindex g φ) :=
  chart_of_coordinates_injective (by rw [chart_of_coordinates_action, chart_of_coordinates_inverse h, chart_of_coordinates_inverse (h.chart_action_reindex g)])
theorem reindex_local_component (ι : ℕ ↪ ℕ) (g : residue_linear_subgroup p) : local_component_lifting p (exists_reindex_transcendence_basis p ι g) = exists_reindex_transcendence_basis p ι (local_component_lifting p g) := by
  refine local_component_eq_to_real fun n => ?_
  by_cases h : n ∈ Set.range ι
  · obtain ⟨m, rfl⟩ := h
    rw [← reindex_basis, reindex_apply_rescale, chart_reindex, chart_of_coordinates_action, basis_eq_coordinate_functional, ← chart_action_reindex_comm, reindex_coordinate_functional]
  · rw [reindex_fixes_coordinate_outside_range ι g h, reindex_fixes_basis_outside_range ι _ h, basis_eq_coordinate_functional]

end Ari_102.PrimeLocalAnalysis
