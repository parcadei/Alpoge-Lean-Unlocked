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
  filter_upwards [hg, hh] with n h1 h2; show g (h (e p n)) = e p n; rw [h2, h1]
theorem eventually_fixed_by_inverse {g : finite_coordinate_space p ≃ₗ[ZMod p] finite_coordinate_space p} (hg : ∀ᶠ n in atTop, g (e p n) = e p n) :
    ∀ᶠ n in atTop, (g⁻¹) (e p n) = e p n := by
  filter_upwards [hg] with n h1; exact (LinearEquiv.symm_apply_eq g).2 h1.symm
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
    (h : ∀ n, f (e p n) = g (e p n)) : f = g := by
  refine Finsupp.lhom_ext fun n b => ?_; rw [← Finsupp.smul_single_one, map_smul, map_smul]
  exact congrArg (b • ·) (h n)
private theorem residue_linear_subgroup.linear_map_ext_on_coordinates {g h : residue_linear_subgroup p} (H : ∀ n, g.1 (e p n) = h.1 (e p n)) : g = h :=
  Subtype.ext (LinearEquiv.toLinearMap_injective
    (Ari_102.PrimeLocalAnalysis.linear_map_ext_on_coordinates (f := g.1.toLinearMap) (g := h.1.toLinearMap) H))
private theorem coordinate_functional_apply (n : ℕ) (v : finite_coordinate_space p) : indexed_coordinate_functional p n v = v n := rfl
private theorem chart_action_reindex_apply (g : residue_linear_subgroup p) (φ : CommonFormallyEtaleHypersurfaceChart p) (v) : chart_action_reindex g φ v = φ (g.1.symm v) := rfl
private theorem chart_reindex_eq_iff {g : residue_linear_subgroup p} {φ ψ : CommonFormallyEtaleHypersurfaceChart p} : chart_action_reindex g φ = ψ ↔ ∀ v, ψ (g.1 v) = φ v := by
  constructor
  · rintro rfl v; rw [chart_action_reindex_apply, LinearEquiv.symm_apply_apply]
  · intro h
    exact LinearMap.ext fun v => by rw [chart_action_reindex_apply, ← h, LinearEquiv.apply_symm_apply]
private theorem chart_reindex_eq_of_basis {g : residue_linear_subgroup p} {φ ψ : CommonFormallyEtaleHypersurfaceChart p} (h : ∀ n, ψ (g.1 (e p n)) = φ (e p n)) :
    chart_action_reindex g φ = ψ :=
  chart_reindex_eq_iff.2 fun v => LinearMap.congr_fun (linear_map_ext_on_coordinates (f := ψ ∘ₗ g.1.toLinearMap) (g := φ) h) v
private theorem chart_action_mul (g h : residue_linear_subgroup p) (φ : CommonFormallyEtaleHypersurfaceChart p) : chart_action_reindex (g * h) φ = chart_action_reindex g (chart_action_reindex h φ) := rfl
private theorem eventually_zero (v : finite_coordinate_space p) : ∀ᶠ n in atTop, v n = 0 := by
  have h : ∀ᶠ n in Filter.cofinite, v n = 0 := Filter.eventually_cofinite.2
    (v.support.finite_toSet.subset fun n hn => Finsupp.mem_support_iff.2 hn)
  rwa [Nat.cofinite_eq_atTop] at h
theorem exponent_ne_zero_1 (n : ℕ) : e p n ≠ 0 := Finsupp.single_ne_zero.2 one_ne_zero
@[simp] theorem coordinate_functional_apply_basis (i j : ℕ) : indexed_coordinate_functional p i (e p j) = if i = j then 1 else 0 := by
  rw [coordinate_functional_apply, e, Finsupp.single_apply]
  split_ifs <;> first | rfl | (exfalso; omega)
theorem coordinate_functional_condition (n : ℕ) : etale_chart_condition p (indexed_coordinate_functional p n) := by
  refine ⟨fun h => ?_, Filter.eventually_atTop.2 ⟨n + 1, fun m hm => ?_⟩⟩
  · have := LinearMap.congr_fun h (e p n)
    simp at this
  · rw [coordinate_functional_apply_basis]
    split_ifs <;> first | rfl | (exfalso; omega)
theorem etale_chart_condition.chart_action_reindex {φ : CommonFormallyEtaleHypersurfaceChart p} (h : etale_chart_condition p φ) (g : residue_linear_subgroup p) : etale_chart_condition p (chart_action_reindex g φ) := by
  have hg : ∀ᶠ n in atTop, g.1 (e p n) = e p n := g.2
  refine ⟨fun h0 => h.1 (LinearMap.ext fun v => ?_), ?_⟩
  · have := LinearMap.congr_fun h0 (g.1 v)
    rwa [chart_action_reindex_apply, LinearEquiv.symm_apply_apply] at this
  · filter_upwards [h.2, hg] with n h1 h2
    rw [chart_action_reindex_apply, (LinearEquiv.symm_apply_eq _).2 h2.symm, h1]
theorem etale_chart_condition.smul {φ : CommonFormallyEtaleHypersurfaceChart p} (h : etale_chart_condition p φ) {c : ZMod p} (hc : c ≠ 0) : etale_chart_condition p (c • φ)
    := ⟨smul_ne_zero hc h.1, h.2.mono fun n hn => by rw [LinearMap.smul_apply, hn,
      _root_.smul_zero]⟩
private def coordinate_plane_map : (Fin 2 → ZMod p) →ₗ[ZMod p] finite_coordinate_space p :=
  (LinearMap.proj 1).smulRight (e p 0) + (LinearMap.proj 0).smulRight (e p 1)
private def coordinate_pair_projection : finite_coordinate_space p →ₗ[ZMod p] (Fin 2 → ZMod p) := LinearMap.pi ![indexed_coordinate_functional p 1, indexed_coordinate_functional p 0]
private theorem swap_coordinates_eq_sum (x : Fin 2 → ZMod p) : coordinate_plane_map x = x 1 • e p 0 + x 0 • e p 1 := rfl
private theorem residue_pair_left_inverse (x : Fin 2 → ZMod p) : coordinate_pair_projection (coordinate_plane_map x) = x := by
  ext i; fin_cases i <;> simp [coordinate_pair_projection, swap_coordinates_eq_sum]
private theorem basis_projection_eq_zero {n : ℕ} (hn : 2 ≤ n) : coordinate_pair_projection (e p n) = 0 := by
  have h0 : n ≠ 0 := by omega
  have h1 : n ≠ 1 := by omega
  ext i
  fin_cases i <;> simp [coordinate_pair_projection, h0.symm, h1.symm]
private theorem coordinate_pair_eq_zero {n : ℕ} (hn : 2 ≤ n) (x : Fin 2 → ZMod p) : indexed_coordinate_functional p n (coordinate_plane_map x) =
    0 := by
  have h0 : n ≠ 0 := by omega
  have h1 : n ≠ 1 := by omega
  simp [swap_coordinates_eq_sum, h0, h1]
private theorem projective_line_vector_eq_rep (s : OnePoint (ZMod p)) : projective_line_vector_1 s = coordinate_plane_map (PairedGeneratorFrames.rep s) := by
  induction s using OnePoint.rec <;> simp [projective_line_vector_1, swap_coordinates_eq_sum]
private theorem plucker_coordinates_of_representative (s : OnePoint (ZMod p)) (v : finite_coordinate_space p) :
    projective_functional s v = PairedGeneratorFrames.plucker_coordinates (PairedGeneratorFrames.rep s) (coordinate_pair_projection v) := by
  induction s using OnePoint.rec <;> simp [projective_functional, PairedGeneratorFrames.plucker_coordinates, coordinate_pair_projection, coordinate_functional_apply]
private theorem projective_functional_eq_zero_iff {s t : OnePoint (ZMod p)} : projective_functional s (projective_line_vector_1 t) = 0 ↔ s = t := by
  rw [plucker_coordinates_of_representative, projective_line_vector_eq_rep, residue_pair_left_inverse, PairedGeneratorFrames.plucker_eq_zero_iff_eq]
private theorem exists_ne_one_point (s : OnePoint (ZMod p)) : ∃ t, t ≠ s := by
  induction s using OnePoint.rec
  · exact ⟨((0 : ZMod p) : OnePoint (ZMod p)), OnePoint.coe_ne_infty 0⟩
  · exact ⟨OnePoint.infty, OnePoint.infty_ne_coe _⟩
theorem basis_add_smul_ne_zero (s : OnePoint (ZMod p)) : projective_line_vector_1 s ≠ 0 := by
  intro h; obtain ⟨t, ht⟩ := exists_ne_one_point s; exact ht (projective_functional_eq_zero_iff.1 (by rw [h, map_zero]))
theorem projective_point_condition_2 (s : OnePoint (ZMod p)) : etale_chart_condition p (projective_functional s) := by
  obtain ⟨t, ht⟩ := exists_ne_one_point s
  refine ⟨fun h => ht.symm (projective_functional_eq_zero_iff.1 (by rw [h, LinearMap.zero_apply])),
    Filter.eventually_atTop.2 ⟨2, fun n hn => ?_⟩⟩
  rw [plucker_coordinates_of_representative, basis_projection_eq_zero hn]; simp [PairedGeneratorFrames.plucker_coordinates]
theorem projective_pairing_eq_zero_iff {s t : OnePoint (ZMod p)} : projective_functional s (projective_line_vector_1 t) = 0 ↔ s = t := projective_functional_eq_zero_iff
theorem residue_linear_subgroup.eventually_fixed_coordinate_functional (g : residue_linear_subgroup p) : ∀ᶠ n in atTop, chart_action_reindex g (indexed_coordinate_functional p n) = indexed_coordinate_functional p n := by
  have hg : ∀ᶠ n in atTop, g.1 (e p n) = e p n := g.2
  obtain ⟨N, hN⟩ := Filter.eventually_atTop.1 hg
  have hfin : ∀ᶠ n in atTop, ∀ m : Fin N, g.1 (e p m) n = 0 :=
    Filter.eventually_all.2 fun m => eventually_zero _
  filter_upwards [hfin, Filter.eventually_ge_atTop N] with n hn h_le_7275
  refine chart_reindex_eq_of_basis fun m => ?_; rcases lt_or_ge m N with hm | hm
  · rw [coordinate_functional_apply, (hn ⟨m, hm⟩ : g.1 (e p m) n = 0), coordinate_functional_apply_basis]
    split_ifs <;> first | rfl | (exfalso; omega)
  · rw [hN m hm]
private theorem residue_linear_subgroup.exists_map_of_biorthogonal_families {n : ℕ} (v w : Fin n → finite_coordinate_space p) (φ ψ : Fin n → CommonFormallyEtaleHypersurfaceChart p)
    (hφ : ∀ i, etale_chart_condition p (φ i)) (hψ : ∀ i, etale_chart_condition p (ψ i))
    (h_loc_2569 : ∀ i j, φ i (v j) = if i = j then 1 else 0) (h_loc_17515 : ∀ i j, ψ i (w j) = if i = j then 1
        else 0)
    (hφw : ∀ i j, φ i (w j) = 0) (h_loc_13641 : ∀ i j, ψ i (v j) = 0) :
    ∃ g : residue_linear_subgroup p, ∀ i, g.1 (v i) = w i ∧ Ari_102.PrimeLocalAnalysis.chart_action_reindex g (φ i) = ψ i := by
  obtain ⟨g, h_loc_6259, h_ne_zero_1036, hfix⟩ := PairedGeneratorFrames.exists_map_of_biorthogonal_families v w φ ψ h_loc_2569 h_loc_17515 hφw h_loc_13641
  have hmem : g ∈ residue_linear_subgroup p := by
    show ∀ᶠ m in atTop, g (e p m) = e p m
    filter_upwards [Filter.eventually_all.2 fun i => (hφ i).2,
      Filter.eventually_all.2 fun i => (hψ i).2] with m h1 h2
    exact hfix _ h1 h2
  exact ⟨⟨g, hmem⟩, fun i => ⟨h_loc_6259 i, LinearMap.ext fun x => h_ne_zero_1036 i x⟩⟩
theorem residue_linear_subgroup.linear_independent_of_local_matrix {n : ℕ} (v : Fin n → finite_coordinate_space p) (φ : Fin n → CommonFormallyEtaleHypersurfaceChart p)
    (hφ : ∀ i, etale_chart_condition p (φ i)) (h : ∀ i j, φ i (v j) = if i = j then 1 else 0) :
    ∃ g : residue_linear_subgroup p, ∀ i : Fin n, g.1 (e p i) = v i ∧ chart_action_reindex g (indexed_coordinate_functional p i) = φ i := by
  have exi_115 : ∀ᶠ m in atTop, (∀ i, φ i (e p m) = 0) ∧ ∀ j, v j m = 0 :=
    (Filter.eventually_all.2 fun i => (hφ i).2).and
      (Filter.eventually_all.2 fun j => eventually_zero (v j))
  obtain ⟨N, hN⟩ := Filter.eventually_atTop.1 exi_115
  have hδ : ∀ (a : ℕ) (i j : Fin n), indexed_coordinate_functional p (a + i) (e p (a + j)) = if i = j then 1 else 0 := by
    intro a i j; rw [coordinate_functional_apply_basis]; by_cases hij : i = j <;> simp [hij, Fin.val_inj]
  have eva_108 : ∀ a b, a ≠ b → indexed_coordinate_functional p a (e p b) = 0 := fun a b h => by rw [coordinate_functional_apply_basis, ite_eq_right h]
  obtain ⟨g₁, hg₁⟩ := residue_linear_subgroup.exists_map_of_biorthogonal_families (fun i : Fin n => e p i) (fun i => e p (N + n + i))
    (fun i => indexed_coordinate_functional p i) (fun i => indexed_coordinate_functional p (N + n + i)) (fun _ => coordinate_functional_condition _)
    (fun _ => coordinate_functional_condition _) (by simpa using hδ 0) (hδ _)
    (fun i j => eva_108 _ _ (by have := i.isLt; omega))
    (fun i j => eva_108 _ _ (by have := j.isLt; omega))
  obtain ⟨g₂, hg₂⟩ := residue_linear_subgroup.exists_map_of_biorthogonal_families (fun i : Fin n => e p (N + n + i)) v
    (fun i => indexed_coordinate_functional p (N + n + i)) φ (fun _ => coordinate_functional_condition _) hφ (hδ _) h
    (fun i j => by rw [coordinate_functional_apply]; exact (hN _ (by omega)).2 j)
    (fun i j => (hN _ (by omega)).1 i)
  refine ⟨g₂ * g₁, fun i => ⟨?_, ?_⟩⟩
  · show g₂.1 (g₁.1 (e p i)) = v i; rw [(hg₁ i).1, (hg₂ i).1]
  · rw [chart_action_mul, (hg₁ i).2, (hg₂ i).2]
private theorem exists_convergent_approximating_family (φ : CommonFormallyEtaleHypersurfaceChart p) (N : ℕ) : ∃ ψ : CommonFormallyEtaleHypersurfaceChart p, (∀ᶠ n in atTop, ψ (e p n) = 0) ∧
    ∀ v : finite_coordinate_space p, (∀ n ≥ N, v n = 0) → ψ v = φ v := by
  refine ⟨{ toFun := fun v => φ (v.filter (· < N))
            map_add' := fun v w => by rw [Finsupp.filter_add, map_add]
            map_smul' := fun c v => by rw [Finsupp.filter_smul, map_smul]; rfl },
    Filter.eventually_atTop.2 ⟨N, fun n hn => ?_⟩, fun v wed_100 => ?_⟩
  · show φ ((e p n).filter (· < N)) = 0
    rw [e, Finsupp.filter_single_of_neg (· < N) (show ¬ n < N by omega), map_zero]
  · show φ (v.filter (· < N)) = φ v
    rw [(Finsupp.filter_eq_self_iff _ _).2 fun x hx => ?_]; by_contra h; exact hx (wed_100 x (by omega))
theorem exists_separating_linear_forms {n : ℕ} (v : Fin n → finite_coordinate_space p) (wed_100 : LinearIndependent (ZMod p) v) :
    ∃ φ : Fin n → CommonFormallyEtaleHypersurfaceChart p, (∀ i, etale_chart_condition p (φ i)) ∧ ∀ i j, φ i (v j) = if i = j then 1 else 0 := by
  obtain ⟨φ, hφ⟩ := PairedGeneratorFrames.exists_common_homogeneous_denominator v wed_100
  obtain ⟨N, hN⟩ := Filter.eventually_atTop.1
    (Filter.eventually_all.2 fun j => eventually_zero (v j))
  choose ψ hψ using fun i => exists_convergent_approximating_family (φ i) N
  have h_loc_16134 : ∀ i j, ψ i (v j) = if i = j then 1 else 0 := fun i j => by
    rw [(hψ i).2 _ fun m hm => hN m hm j, hφ]
  exact ⟨ψ, fun i => ⟨fun h0 => by simpa [h0] using h_loc_16134 i i, (hψ i).1⟩, h_loc_16134⟩
theorem exists_dual_vectors_of_linear_independent {n : ℕ} (φ : Fin n → CommonFormallyEtaleHypersurfaceChart p) (hφ : LinearIndependent (ZMod p) φ) :
    ∃ v : Fin n → finite_coordinate_space p, ∀ i j, φ i (v j) = if i = j then 1 else 0 := PairedGeneratorFrames.exists_dual_vectors_of_independent φ hφ
theorem residue_linear_subgroup.exists_projective_map_of_distinct_triples {s t u s' t' u' : OnePoint (ZMod p)} (h₁ : s ≠ t) (h₂ : s ≠ u) (h₃ : t ≠ u)
    (h₁' : s' ≠ t') (h₂' : s' ≠ u') (h₃' : t' ≠ u') :
    ∃ (g : residue_linear_subgroup p) (γ : Matrix.GeneralLinearGroup (Fin 2) (ZMod p)) (π : Equiv.Perm (OnePoint (ZMod
        p))),
      π s = s' ∧ π t = t' ∧ π u = u' ∧ (∀ c, π c = γ • c) ∧
      (∀ n ≥ 2, g.1 (e p n) = e p n ∧ chart_action_reindex g (indexed_coordinate_functional p n) = indexed_coordinate_functional p n) ∧
      ∀ c, (∃ r : ZMod p, r ≠ 0 ∧ g.1 (projective_line_vector_1 c) = r • projective_line_vector_1 (π c)) ∧
        ∃ r : ZMod p, r ≠ 0 ∧ chart_action_reindex g (projective_functional c) = r • projective_functional (π c) := by
  obtain ⟨γ, hs, ht, hu⟩ := PairedGeneratorFrames.exists_ordered_coprime_sum h₁ h₂ h₃ h₁' h₂' h₃'
  let L := (Matrix.GeneralLinearGroup.toLin γ).toLinearEquiv
  obtain ⟨ρ, hρ⟩ := PairedGeneratorFrames.exists_lift_linear_equiv_hom (K := ZMod p) (inc := coordinate_plane_map) (pr := coordinate_pair_projection)
    residue_pair_left_inverse
  have h_loc_11077 : ∀ n ≥ 2, ρ L (e p n) = e p n := fun n hn => by rw [hρ, basis_projection_eq_zero hn]; simp
  have hmem : ρ L ∈ residue_linear_subgroup p := show ∀ᶠ n in atTop, ρ L (e p n) = e p n from
    Filter.eventually_atTop.2 ⟨2, h_loc_11077⟩
  obtain ⟨g, hg⟩ : ∃ g : residue_linear_subgroup p, ∀ v, g.1 v = v + coordinate_plane_map (Matrix.mulVec γ.val (coordinate_pair_projection v) -
      coordinate_pair_projection v) :=
    ⟨⟨ρ L, hmem⟩, fun v => hρ L v⟩
  have hpr : ∀ v, coordinate_pair_projection (g.1 v) = Matrix.mulVec γ.val (coordinate_pair_projection v) := fun v => by
    rw [hg, map_add, residue_pair_left_inverse]; abel
  have dif_105 : γ.val.det ≠ 0 := fun h0 => by
    have := congrArg Matrix.det (Units.mul_inv γ)
    rw [Matrix.det_mul, h0, zero_mul, Matrix.det_one] at this; exact zero_ne_one this
  refine ⟨g, γ, MulAction.toPerm γ, hs, ht, hu, fun c => rfl, fun n hn => ⟨?_, ?_⟩, fun c => ?_⟩
  · rw [hg, basis_projection_eq_zero hn]; simp
  · exact chart_reindex_eq_iff.2 fun v => by rw [hg, map_add, coordinate_pair_eq_zero hn, add_zero]
  · obtain ⟨r, hr0, hr⟩ := PairedGeneratorFrames.exists_smul_projective_rep γ c
    refine ⟨⟨r, hr0, ?_⟩, γ.val.det⁻¹ * r, mul_ne_zero (inv_ne_zero dif_105) hr0,
      chart_reindex_eq_iff.2 fun v => ?_⟩
    · show g.1 (projective_line_vector_1 c) = r • projective_line_vector_1 (γ • c)
      rw [hg, projective_line_vector_eq_rep, residue_pair_left_inverse, hr, projective_line_vector_eq_rep, ← map_add, add_sub_cancel, map_smul]
    · have key : r * projective_functional (γ • c) (g.1 v) = γ.val.det * projective_functional c v := by
        rw [plucker_coordinates_of_representative, plucker_coordinates_of_representative, hpr, ← PairedGeneratorFrames.plucker_coordinates_mul_vec, hr,
          PairedGeneratorFrames.plucker_smul_left]
      show γ.val.det⁻¹ * r * projective_functional (γ • c) (g.1 v) = projective_functional c v
      rw [mul_assoc, key, inv_mul_cancel_left₀ dif_105]
theorem dom_congr_mem_residue_group (σ : Equiv.Perm ℕ) (h : ∀ᶠ n in atTop, σ n = n) :
    Finsupp.domLCongr (M := ZMod p) (R := ZMod p) σ ∈ residue_linear_subgroup p := by
  show ∀ᶠ n in atTop, Finsupp.domLCongr (M := ZMod p) (R := ZMod p) σ (e p n) = e p n
  filter_upwards [h] with n hn; rw [e, Finsupp.domLCongr_single, hn]
def residue_action_of_fin_perm (σ : Equiv.Perm ℕ) (h : ∀ᶠ n in atTop, σ n = n) : residue_linear_subgroup p := ⟨_, dom_congr_mem_residue_group σ h⟩
theorem eventually_swap_eq (i j : ℕ) : ∀ᶠ n in atTop, Equiv.swap i j n = n := by
  filter_upwards [Filter.eventually_gt_atTop (i + j)] with n hn
  exact Equiv.swap_apply_of_ne_of_ne (by omega) (by omega)
def residue_elementary_transform (p : ℕ) [Fact p.Prime] (i j : ℕ) : residue_linear_subgroup p := residue_action_of_fin_perm (Equiv.swap i j) (eventually_swap_eq i j)
@[simp] theorem measure_relation_eq (σ h n) : (residue_action_of_fin_perm (p := p) σ h).1 (e p n) = e p (σ n) :=
  Finsupp.domLCongr_single σ n (1 : ZMod p)
@[simp] theorem chart_action_perm (σ h n) : chart_action_reindex (residue_action_of_fin_perm (p := p) σ h) (indexed_coordinate_functional p n) = indexed_coordinate_functional p (σ n) :=
  chart_reindex_eq_of_basis fun m => by simp only [measure_relation_eq, coordinate_functional_apply_basis, σ.injective.eq_iff]
def rescale_invariant_form (ι : ℕ ↪ ℕ) : finite_coordinate_space p →ₗ[ZMod p] finite_coordinate_space p := Finsupp.lmapDomain _ _ ι
def chart_condition_reindex (ι : ℕ ↪ ℕ) (φ : CommonFormallyEtaleHypersurfaceChart p) : CommonFormallyEtaleHypersurfaceChart p := φ ∘ₗ Finsupp.lcomapDomain ι ι.injective
def subsequence_embedding : ℕ ↪ ℕ := ⟨Nat.succ, Nat.succ_injective⟩
@[simp] theorem subsequence_embedding_eq_succ (n : ℕ) : subsequence_embedding n = n + 1 := rfl
private def coordinate_reindex_1 (ι : ℕ ↪ ℕ) : finite_coordinate_space p →ₗ[ZMod p] finite_coordinate_space p := Finsupp.lcomapDomain ι ι.injective
private theorem descend_apply (ι : ℕ ↪ ℕ) (v : finite_coordinate_space p) (n : ℕ) : coordinate_reindex_1 ι v n = v (ι n) := rfl
private theorem up_add_glue_neg_eq_self (ι : ℕ ↪ ℕ) (v : finite_coordinate_space p) : coordinate_reindex_1 ι (rescale_invariant_form ι v) = v := by
  ext n; rw [descend_apply]; exact Finsupp.mapDomain_apply_of_injective ι.injective v n
private theorem restrict_basis_outside_range (ι : ℕ ↪ ℕ) {n : ℕ} (h : n ∉ Set.range ι) : coordinate_reindex_1 ι (e p n) = 0 := by
  ext m; rw [descend_apply, e, Finsupp.single_apply, ite_eq_right fun hm => h ⟨m, hm.symm⟩]; rfl
private theorem chart_reindex_apply (ι : ℕ ↪ ℕ) (φ : CommonFormallyEtaleHypersurfaceChart p) (v : finite_coordinate_space p) : chart_condition_reindex ι φ v = φ (coordinate_reindex_1 ι v) := rfl
private theorem chart_reindex_zero_off_range (ι : ℕ ↪ ℕ) (φ : CommonFormallyEtaleHypersurfaceChart p) {n : ℕ} (h : n ∉ Set.range ι) : chart_condition_reindex ι φ (e p n) = 0
    := by rw [chart_reindex_apply, restrict_basis_outside_range ι h, map_zero]
private theorem coordinate_rescale_eq_zero_1 (ι : ℕ ↪ ℕ) {n : ℕ} (h : n ∉ Set.range ι) (v : finite_coordinate_space p) : indexed_coordinate_functional p n (rescale_invariant_form ι
    v) = 0 := Finsupp.mapDomain_of_notMem_range _ _ h
private theorem eventually_of_embedding_and_complement (ι : ℕ ↪ ℕ) {P : ℕ → Prop} (h : ∀ᶠ n in atTop, P (ι n))
    (h' : ∀ n ∉ Set.range ι, P n) : ∀ᶠ n in atTop, P n := by
  obtain ⟨N, hN⟩ := Filter.eventually_atTop.1 h
  refine Filter.eventually_atTop.2 ⟨(Finset.range N).sup ι + 1, fun m hm => ?_⟩
  by_cases hr : m ∈ Set.range ι
  · obtain ⟨k, rfl⟩ := hr
    refine hN k (not_lt.1 fun hk => ?_)
    have := Finset.le_sup (f := (ι : ℕ → ℕ)) (Finset.mem_range.2 hk); omega
  · exact h' m hr
@[simp] theorem reindex_basis (ι : ℕ ↪ ℕ) (n) : rescale_invariant_form ι (e p n) = e p (ι n) := Finsupp.mapDomain_single
@[simp] theorem reindex_coordinate_functional (ι : ℕ ↪ ℕ) (n) : chart_condition_reindex ι (indexed_coordinate_functional p n) = indexed_coordinate_functional p (ι n) :=
  LinearMap.ext fun v => by rw [chart_reindex_apply, coordinate_functional_apply, coordinate_functional_apply, descend_apply]
@[simp] theorem reindex_chart_apply (ι : ℕ ↪ ℕ) (φ : CommonFormallyEtaleHypersurfaceChart p) (v) : chart_condition_reindex ι φ (rescale_invariant_form ι v) = φ v := by
  rw [chart_reindex_apply, up_add_glue_neg_eq_self]
theorem up_injective_1 (ι : ℕ ↪ ℕ) : Function.Injective (rescale_invariant_form (p := p) ι) :=
  fun v w hvw => by rw [← up_add_glue_neg_eq_self ι v, hvw, up_add_glue_neg_eq_self]
theorem etale_chart_condition.chart_condition_reindex {φ : CommonFormallyEtaleHypersurfaceChart p} (h : etale_chart_condition p φ) (ι : ℕ ↪ ℕ) : etale_chart_condition p (chart_condition_reindex ι φ) := by
  refine ⟨fun h0 => h.1 (LinearMap.ext fun v => ?_),
    eventually_of_embedding_and_complement ι ?_ fun n hn => chart_reindex_zero_off_range ι φ hn⟩
  · rw [← reindex_chart_apply ι φ v, h0]; rfl
  · filter_upwards [h.2] with n hn
    rw [← reindex_basis, reindex_chart_apply, hn]
theorem exists_action_fixing_complement (ι : ℕ ↪ ℕ) : ∃ ρ : residue_linear_subgroup p →* residue_linear_subgroup p, ∀ g,
    (∀ v, (ρ g).1 (rescale_invariant_form ι v) = rescale_invariant_form ι (g.1 v)) ∧ ∀ n ∉ Set.range ι, (ρ g).1 (e p n) = e p n := by
  obtain ⟨ρ₀, h_le_1312⟩ := PairedGeneratorFrames.exists_lift_linear_equiv_hom (K := ZMod p) (inc := rescale_invariant_form (p := p) ι)
    (pr := coordinate_reindex_1 ι) (up_add_glue_neg_eq_self ι)
  have hfix : ∀ (g : finite_coordinate_space p ≃ₗ[ZMod p] finite_coordinate_space p) n, n ∉ Set.range ι → ρ₀ g (e p n) = e p n :=
    fun g n hn => by
      rw [h_le_1312, restrict_basis_outside_range ι hn]; simp
  have height_linear_forms_le : ∀ (g : finite_coordinate_space p ≃ₗ[ZMod p] finite_coordinate_space p) v, ρ₀ g (rescale_invariant_form ι v) = rescale_invariant_form ι (g v) := fun g v => by
    rw [h_le_1312, up_add_glue_neg_eq_self, ← map_add, add_sub_cancel]
  have hmem : ∀ g : residue_linear_subgroup p, ρ₀ g.1 ∈ residue_linear_subgroup p := fun g => by
    have hg : ∀ᶠ n in atTop, g.1 (e p n) = e p n := g.2; show ∀ᶠ n in atTop, ρ₀ g.1 (e p n) = e p n
    refine eventually_of_embedding_and_complement ι ?_ fun n hn => hfix _ n hn; filter_upwards [hg] with n hn
    rw [← reindex_basis, height_linear_forms_le, hn]
  exact ⟨(ρ₀.comp (residue_linear_subgroup p).subtype).codRestrict (residue_linear_subgroup p) hmem,
    fun g => ⟨fun v => height_linear_forms_le g.1 v, fun n hn => hfix g.1 n hn⟩⟩
def exists_reindex_transcendence_basis (p : ℕ) [Fact p.Prime] (ι : ℕ ↪ ℕ) : residue_linear_subgroup p →* residue_linear_subgroup p := (exists_action_fixing_complement ι).choose
theorem reindex_apply_rescale (ι : ℕ ↪ ℕ) (g : residue_linear_subgroup p) (v) : (exists_reindex_transcendence_basis p ι g).1 (rescale_invariant_form ι v) = rescale_invariant_form ι (g.1 v) :=
  ((exists_action_fixing_complement ι).choose_spec g).1 v
theorem reindex_fixes_basis_outside_range (ι : ℕ ↪ ℕ) (g : residue_linear_subgroup p) {n} (h : n ∉ Set.range ι) : (exists_reindex_transcendence_basis p ι g).1 (e p n) = e p n
    := ((exists_action_fixing_complement ι).choose_spec g).2 n h
theorem chart_action_reindex_comm (ι : ℕ ↪ ℕ) (g : residue_linear_subgroup p) (φ) : chart_action_reindex (exists_reindex_transcendence_basis p ι g) (chart_condition_reindex ι φ) = chart_condition_reindex ι (chart_action_reindex g φ)
    := by
  refine chart_reindex_eq_of_basis fun n => ?_; by_cases hn : n ∈ Set.range ι
  · obtain ⟨k, rfl⟩ := hn
    rw [← reindex_basis, reindex_apply_rescale, reindex_chart_apply, reindex_chart_apply, chart_action_reindex_apply, LinearEquiv.symm_apply_apply]
  · rw [reindex_fixes_basis_outside_range ι g hn, chart_reindex_zero_off_range ι _ hn, chart_reindex_zero_off_range ι _ hn]
theorem reindex_fixes_coordinate_outside_range (ι : ℕ ↪ ℕ) (g : residue_linear_subgroup p) {n} (h : n ∉ Set.range ι) :
    chart_action_reindex (exists_reindex_transcendence_basis p ι g) (indexed_coordinate_functional p n) = indexed_coordinate_functional p n := by
  refine chart_reindex_eq_of_basis fun m => ?_; by_cases hm : m ∈ Set.range ι
  · obtain ⟨k, rfl⟩ := hm; rw [← reindex_basis, reindex_apply_rescale, coordinate_rescale_eq_zero_1 ι h, coordinate_rescale_eq_zero_1 ι h]
  · rw [reindex_fixes_basis_outside_range ι g hm]
private theorem reindex_basis_unique {ι : ℕ ↪ ℕ} {g h : residue_linear_subgroup p} (h₁ : ∀ n, h.1 (e p (ι n)) = rescale_invariant_form ι (g.1 (e p n)))
    (h₂ : ∀ n ∉ Set.range ι, h.1 (e p n) = e p n) : exists_reindex_transcendence_basis p ι g = h := by
  refine residue_linear_subgroup.linear_map_ext_on_coordinates fun n => ?_; by_cases hn : n ∈ Set.range ι
  · obtain ⟨k, rfl⟩ := hn; rw [h₁, ← reindex_basis, reindex_apply_rescale]
  · rw [reindex_fixes_basis_outside_range ι g hn, h₂ n hn]
theorem reindex_elementary_transform (ι : ℕ ↪ ℕ) (i j) : exists_reindex_transcendence_basis p ι (residue_elementary_transform p i j) = residue_elementary_transform p (ι i) (ι j) := by
  refine reindex_basis_unique (fun n => ?_) fun n hn => ?_
  · rw [residue_elementary_transform, residue_elementary_transform, measure_relation_eq, measure_relation_eq, reindex_basis, ι.injective.swap_apply]
  · rw [residue_elementary_transform, measure_relation_eq, Equiv.swap_apply_of_ne_of_ne (fun h => hn ⟨i, h.symm⟩)
      (fun h => hn ⟨j, h.symm⟩)]
private theorem not_mem_range_embedding_iff {n : ℕ} : n ∉ Set.range subsequence_embedding ↔ n = 0 := by
  constructor
  · intro h
    by_contra h0; exact h ⟨n - 1, by rw [subsequence_embedding_eq_succ]; omega⟩
  · rintro rfl ⟨k, hk⟩; rw [subsequence_embedding_eq_succ] at hk; omega
private theorem extend_restrict_eq_self {v : finite_coordinate_space p} (h : indexed_coordinate_functional p 0 v = 0) : rescale_invariant_form subsequence_embedding (coordinate_reindex_1 subsequence_embedding v) = v := by
  ext n; rcases n with _ | k
  · show indexed_coordinate_functional p 0 (rescale_invariant_form subsequence_embedding (coordinate_reindex_1 subsequence_embedding v)) = indexed_coordinate_functional p 0 v
    rw [coordinate_rescale_eq_zero_1 subsequence_embedding (not_mem_range_embedding_iff.2 rfl), h]
  · exact Finsupp.mapDomain_apply_of_injective subsequence_embedding.injective _ k
theorem exists_residue_action_lift (g : residue_linear_subgroup p) (h : g.1 (e p 0) = e p 0) (h' : chart_action_reindex g (indexed_coordinate_functional p 0) = indexed_coordinate_functional
    p 0) :
    ∃ g', exists_reindex_transcendence_basis p subsequence_embedding g' = g := by
  have hk : ∀ v, indexed_coordinate_functional p 0 (g.1 v) = indexed_coordinate_functional p 0 v := chart_reindex_eq_iff.1 h'
  have hk' : ∀ v, indexed_coordinate_functional p 0 (g.1.symm v) = indexed_coordinate_functional p 0 v := fun v => by
    rw [← hk, LinearEquiv.apply_symm_apply]
  have h0 : (0 : ℕ) ∉ Set.range subsequence_embedding := not_mem_range_embedding_iff.2 rfl
  have height_linear_forms_le : ∀ v, rescale_invariant_form subsequence_embedding (coordinate_reindex_1 subsequence_embedding (g.1 (rescale_invariant_form subsequence_embedding v))) = g.1 (rescale_invariant_form subsequence_embedding v) := fun v =>
    extend_restrict_eq_self (by rw [hk, coordinate_rescale_eq_zero_1 subsequence_embedding h0])
  have h_loc_20714 : ∀ v, rescale_invariant_form subsequence_embedding (coordinate_reindex_1 subsequence_embedding (g.1.symm (rescale_invariant_form subsequence_embedding v))) = g.1.symm (rescale_invariant_form subsequence_embedding v) := fun v =>
    extend_restrict_eq_self (by rw [hk', coordinate_rescale_eq_zero_1 subsequence_embedding h0])
  let L : finite_coordinate_space p ≃ₗ[ZMod p] finite_coordinate_space p := LinearEquiv.ofLinearMap
    (coordinate_reindex_1 subsequence_embedding ∘ₗ g.1.toLinearMap ∘ₗ rescale_invariant_form subsequence_embedding) (coordinate_reindex_1 subsequence_embedding ∘ₗ g.1.symm.toLinearMap ∘ₗ rescale_invariant_form subsequence_embedding)
    (LinearMap.ext fun v => by
      simp [h_loc_20714, up_add_glue_neg_eq_self])
    (LinearMap.ext fun v => by
      simp [height_linear_forms_le, up_add_glue_neg_eq_self])
  have hmem : L ∈ residue_linear_subgroup p := by
    have hg : ∀ᶠ n in atTop, g.1 (e p n) = e p n := g.2; show ∀ᶠ n in atTop, L (e p n) = e p n
    filter_upwards [(Filter.tendsto_add_atTop_nat 1).eventually hg] with n hn
    show coordinate_reindex_1 subsequence_embedding (g.1 (rescale_invariant_form subsequence_embedding (e p n))) = e p n
    rw [reindex_basis, subsequence_embedding_eq_succ, hn, ← subsequence_embedding_eq_succ, ← reindex_basis, up_add_glue_neg_eq_self]
  refine ⟨⟨L, hmem⟩, reindex_basis_unique (fun n => ?_) fun n hn => ?_⟩
  · show g.1 (e p (subsequence_embedding n)) = rescale_invariant_form subsequence_embedding (coordinate_reindex_1 subsequence_embedding (g.1 (rescale_invariant_form subsequence_embedding (e p n)))); rw [height_linear_forms_le, reindex_basis]
  · rw [not_mem_range_embedding_iff.1 hn]; exact h
private theorem exists_perm_of_card_eq (ι : ℕ ↪ ℕ) (n : ℕ) :
    ∃ σ : Equiv.Perm ℕ, (∀ᶠ m in atTop, σ m = m) ∧ ∀ i < n, σ i = ι i := by
  induction n with
  | zero => exact ⟨1, Filter.Eventually.of_forall fun _ => rfl, fun i hi => absurd hi
      (Nat.not_lt_zero _)⟩
  | succ n ih =>
    obtain ⟨σ, hσ, h_loc_14797⟩ := ih; refine ⟨Equiv.swap (σ n) (ι n) * σ, ?_, fun i hi => ?_⟩
    · filter_upwards [hσ, eventually_swap_eq (σ n) (ι n)] with x h1 h2
      rw [Equiv.Perm.mul_apply, h1, h2]
    · rw [Equiv.Perm.mul_apply]
      by_cases combine_arithmetic_bounds : i < n
      · rw [h_loc_14797 i combine_arithmetic_bounds]
        refine Equiv.swap_apply_of_ne_of_ne ?_ (ι.injective.ne (by omega)); rw [← h_loc_14797 i combine_arithmetic_bounds]
        exact σ.injective.ne (by omega)
      · obtain rfl : i = n := by omega
        exact Equiv.swap_apply_left _ _
private theorem tail_image_outside_range_or_in_tail {ι : ℕ ↪ ℕ} {n : ℕ} {σ : Equiv.Perm ℕ} (hσ : ∀ i < n, σ i = ι i) {k : ℕ}
    (hk : n ≤ k) :
    σ k ∉ Set.range ι ∨ ∃ j ≥ n, σ k = ι j := by
  by_cases h : σ k ∈ Set.range ι
  · obtain ⟨j, hj⟩ := h
    refine Or.inr ⟨j, not_lt.1 fun hjn => ?_, hj.symm⟩
    have := σ.injective (hj.symm.trans (hσ j hjn).symm); omega
  · exact Or.inl h
private theorem perm_action_eq_extend_on_support {ι : ℕ ↪ ℕ} {n : ℕ} {σ : Equiv.Perm ℕ} (hfin) (hσ : ∀ i < n, σ i = ι i)
    {v : finite_coordinate_space p}
    (wed_100 : ∀ m ≥ n, v m = 0) : (residue_action_of_fin_perm σ hfin).1 v = rescale_invariant_form ι v := by
  have hsupp : ∀ m ∈ v.support, m < n := fun m hm => by
    by_contra h; exact (Finsupp.mem_support_iff.1 hm) (wed_100 m (by omega))
  have hv' : v = v.sum fun m c => c • e p m :=
    (Finsupp.sum_single v).symm.trans (by simp only [e, Finsupp.smul_single_one])
  rw [hv', Finsupp.sum, map_sum, map_sum]; refine Finset.sum_congr rfl fun m hm => ?_
  rw [map_smul, map_smul, measure_relation_eq, reindex_basis, hσ m (hsupp m hm)]
theorem witt_matrix_estimate (ι : ℕ ↪ ℕ) : ∃ c : ℕ → residue_linear_subgroup p, (∀ v, ∀ᶠ n in atTop, (c n).1 v = rescale_invariant_form ι v) ∧
    (∀ φ, etale_chart_condition p φ → ∀ᶠ n in atTop, chart_action_reindex (c n) φ = chart_condition_reindex ι φ) ∧
    (∀ g, ∀ᶠ n in atTop, c n * g * (c n)⁻¹ = exists_reindex_transcendence_basis p ι g) ∧
    ∀ m ∉ Set.range ι, ∃ f : ℕ → ℕ, Tendsto f atTop atTop ∧
      ∀ n, (c n).1 (e p (f n)) = e p m ∧ chart_action_reindex (c n) (indexed_coordinate_functional p (f n)) = indexed_coordinate_functional p m := by
  choose σ h_loc_22525 hσ using exists_perm_of_card_eq ι
  have hinv : ∀ n x, (residue_action_of_fin_perm (p := p) (σ n) (h_loc_22525 n))⁻¹.1 (e p x) = e p ((σ n).symm x) := by
    intro n x; show (residue_action_of_fin_perm (σ n) (h_loc_22525 n)).1.symm (e p x) = _
    rw [LinearEquiv.symm_apply_eq, measure_relation_eq, Equiv.apply_symm_apply]
  have h_le_8549 : ∀ n x, x < n → (σ n).symm (ι x) = x := fun n x hx => by
    rw [← hσ n x hx, Equiv.symm_apply_apply]
  have hout : ∀ n m, m ∉ Set.range ι → n ≤ (σ n).symm m := fun n m hm => by
    by_contra hk; have := hσ n _ (not_le.1 hk)
    rw [Equiv.apply_symm_apply] at this; exact hm ⟨_, this.symm⟩
  refine ⟨fun n => residue_action_of_fin_perm (σ n) (h_loc_22525 n), fun v => ?_, fun φ hφ => ?_, fun g => ?_, fun m hm => ?_⟩
  · obtain ⟨N, hN⟩ := Filter.eventually_atTop.1 (eventually_zero v)
    exact Filter.eventually_atTop.2
      ⟨N, fun n hn => perm_action_eq_extend_on_support (h_loc_22525 n) (hσ n) fun m hm => hN m (by omega)⟩
  · obtain ⟨N, hN⟩ := Filter.eventually_atTop.1 hφ.2
    refine Filter.eventually_atTop.2 ⟨N, fun n hn => chart_reindex_eq_of_basis fun m => ?_⟩; rw [measure_relation_eq]
    by_cases hm : m < n
    · rw [hσ n m hm, ← reindex_basis, reindex_chart_apply]
    · rcases tail_image_outside_range_or_in_tail (hσ n) (not_lt.1 hm) with h | ⟨j, hj, h⟩
      · rw [chart_reindex_zero_off_range ι φ h, hN m (by omega)]
      · rw [h, ← reindex_basis, reindex_chart_apply, hN m (by omega), hN j (by omega)]
  · have hg : ∀ᶠ n in atTop, g.1 (e p n) = e p n := g.2
    obtain ⟨N, hN⟩ := Filter.eventually_atTop.1 hg
    obtain ⟨M, hM⟩ := Filter.eventually_atTop.1
      (Filter.eventually_all.2 fun k : Fin N => eventually_zero (g.1 (e p k)))
    filter_upwards [Filter.eventually_ge_atTop (N + M)] with n hn
    have hsupp : ∀ m < n, ∀ x ≥ n, g.1 (e p m) x = 0 := fun m hm x hx => by
      rcases lt_or_ge m N with hmN | hmN
      · exact (hM x (by omega) ⟨m, hmN⟩ : g.1 (e p m) x = 0)
      · rw [hN m hmN, e, Finsupp.single_apply]
        split_ifs <;> first | rfl | (exfalso; omega)
    refine (reindex_basis_unique (fun m => ?_) fun m hm => ?_).symm
    · show (residue_action_of_fin_perm (σ n) (h_loc_22525 n)).1 (g.1 ((residue_action_of_fin_perm (σ n) (h_loc_22525 n))⁻¹.1 (e p (ι m)))) =
        rescale_invariant_form ι (g.1 (e p m))
      rw [hinv]; by_cases hm : m < n
      · rw [h_le_8549 n m hm]; exact perm_action_eq_extend_on_support (h_loc_22525 n) (hσ n) (hsupp m hm)
      · have hk : n ≤ (σ n).symm (ι m) := by
          by_contra hk; have := hσ n _ (not_le.1 hk); rw [Equiv.apply_symm_apply] at this
          have := ι.injective this; omega
        rw [hN ((σ n).symm (ι m)) (by omega), measure_relation_eq, Equiv.apply_symm_apply, hN m (by omega),
            reindex_basis]
    · show (residue_action_of_fin_perm (σ n) (h_loc_22525 n)).1 (g.1 ((residue_action_of_fin_perm (σ n) (h_loc_22525 n))⁻¹.1 (e p m))) = e p m
      have := hout n m hm; rw [hinv, hN ((σ n).symm m) (by omega), measure_relation_eq, Equiv.apply_symm_apply]
  · refine ⟨fun n => (σ n).symm m, Filter.tendsto_atTop_mono (fun n => hout n m hm)
      Filter.tendsto_id,
      fun n => ⟨?_, ?_⟩⟩
    · rw [measure_relation_eq, Equiv.apply_symm_apply]
    · rw [chart_action_perm, Equiv.apply_symm_apply]
def chart_of_coordinates (u : finite_coordinate_space p) : CommonFormallyEtaleHypersurfaceChart p := Finsupp.linearCombination (ZMod p) u
private theorem pairing_basis_1 (u : finite_coordinate_space p) (n : ℕ) : chart_of_coordinates u (e p n) = u n := by
  show Finsupp.linearCombination (ZMod p) u (Finsupp.single n 1) = u n
  rw [Finsupp.linearCombination_single, one_smul]
private theorem chart_of_coordinates_injective : Function.Injective (chart_of_coordinates (p := p)) := by
  intro u w h; refine Finsupp.ext fun n => ?_; have := LinearMap.congr_fun h (e p n)
  rwa [pairing_basis_1, pairing_basis_1] at this
private theorem chart_of_coordinates_zero : chart_of_coordinates (0 : finite_coordinate_space p) = 0 := linear_map_ext_on_coordinates fun n => by simp [pairing_basis_1]
private theorem exists_chart_of_eventually_zero {φ : CommonFormallyEtaleHypersurfaceChart p} (h : ∀ᶠ n in atTop, φ (e p n) = 0) : ∃ u, chart_of_coordinates u =
    φ := by
  obtain ⟨N, hN⟩ := Filter.eventually_atTop.1 h
  refine ⟨Finsupp.ofSupportFinite (fun n => φ (e p n))
    ((Set.finite_Iio N).subset fun n hn => ?_), linear_map_ext_on_coordinates fun n => ?_⟩
  · by_contra h'
    exact hn (hN n (by simpa using h'))
  · rw [pairing_basis_1]; rfl
theorem exists_coordinates_of_chart (φ : CommonFormallyEtaleHypersurfaceChart p) : ∃ u : finite_coordinate_space p, etale_chart_condition p φ → chart_of_coordinates u = φ := by
  by_cases h : etale_chart_condition p φ
  · obtain ⟨u, hu⟩ := exists_chart_of_eventually_zero h.2; exact ⟨u, fun _ => hu⟩
  · exact ⟨0, fun h' => absurd h' h⟩
def chart_coordinate_1 (φ : CommonFormallyEtaleHypersurfaceChart p) : finite_coordinate_space p := (exists_coordinates_of_chart φ).choose
theorem chart_of_coordinates_inverse {φ : CommonFormallyEtaleHypersurfaceChart p} (h : etale_chart_condition p φ) : chart_of_coordinates (chart_coordinate_1 φ) = φ :=
  (exists_coordinates_of_chart φ).choose_spec h
theorem etale_chart_of_ne_zero {u : finite_coordinate_space p} (h : u ≠ 0) : etale_chart_condition p (chart_of_coordinates u) := by
  refine ⟨fun h0 => h (chart_of_coordinates_injective (h0.trans chart_of_coordinates_zero.symm)), ?_⟩
  exact (eventually_zero u).mono fun n hn => by rw [pairing_basis_1, hn]
theorem chart_coordinate_of_coordinates {u : finite_coordinate_space p} (h : u ≠ 0) : chart_coordinate_1 (chart_of_coordinates u) = u :=
  chart_of_coordinates_injective (chart_of_coordinates_inverse (etale_chart_of_ne_zero h))
theorem chart_coordinate_ne_zero_1 {φ : CommonFormallyEtaleHypersurfaceChart p} (h : etale_chart_condition p φ) : chart_coordinate_1 φ ≠ 0 :=
  fun h0 => h.1 (by rw [← chart_of_coordinates_inverse h, h0, chart_of_coordinates_zero])
theorem chart_of_coordinates_add (u v : finite_coordinate_space p) : chart_of_coordinates (u + v) = chart_of_coordinates u + chart_of_coordinates v :=
  linear_map_ext_on_coordinates fun n => by
    rw [LinearMap.add_apply, pairing_basis_1, pairing_basis_1, pairing_basis_1, Finsupp.add_apply]
theorem chart_smul (c : ZMod p) (u : finite_coordinate_space p) : chart_of_coordinates (c • u) = c • chart_of_coordinates u :=
  linear_map_ext_on_coordinates fun n => by
    rw [LinearMap.smul_apply, pairing_basis_1, pairing_basis_1, Finsupp.smul_apply]
@[simp] theorem basis_eq_coordinate_functional (n) : chart_of_coordinates (e p n) = indexed_coordinate_functional p n :=
  linear_map_ext_on_coordinates fun m => by rw [pairing_basis_1, coordinate_functional_apply_basis, e, Finsupp.single_apply]
private def coordinate_chart_map : finite_coordinate_space p →ₗ[ZMod p] CommonFormallyEtaleHypersurfaceChart p where
  toFun := chart_of_coordinates
  map_add' := chart_of_coordinates_add
  map_smul' := chart_smul
theorem chart_of_coordinates_comm (u v : finite_coordinate_space p) : chart_of_coordinates u v = chart_of_coordinates v u := by
  refine LinearMap.congr_fun
    (linear_map_ext_on_coordinates (f := chart_of_coordinates u) (g := LinearMap.applyₗ u ∘ₗ coordinate_chart_map) fun n => ?_) v
  rw [pairing_basis_1]; show u n = chart_of_coordinates (e p n) u; rw [basis_eq_coordinate_functional, coordinate_functional_apply]
@[simp] theorem coordinate_functional_eq_basis (n) : chart_coordinate_1 (indexed_coordinate_functional p n) = e p n := by
  rw [← basis_eq_coordinate_functional, chart_coordinate_of_coordinates (exponent_ne_zero_1 n)]
theorem chart_reindex (ι : ℕ ↪ ℕ) (u : finite_coordinate_space p) : chart_of_coordinates (rescale_invariant_form ι u) = chart_condition_reindex ι (chart_of_coordinates u) := by
  refine linear_map_ext_on_coordinates fun m => ?_; rw [pairing_basis_1]; by_cases hm : m ∈ Set.range ι
  · obtain ⟨k, rfl⟩ := hm
    rw [← reindex_basis, reindex_chart_apply, pairing_basis_1]; exact Finsupp.mapDomain_apply_of_injective ι.injective u k
  · rw [chart_reindex_zero_off_range ι _ hm]; exact coordinate_rescale_eq_zero_1 ι hm u
private theorem exists_linear_chart_action (g : residue_linear_subgroup p) :
    ∃ T : finite_coordinate_space p →ₗ[ZMod p] finite_coordinate_space p, ∀ v, chart_of_coordinates (T v) = chart_action_reindex g (chart_of_coordinates v) := by
  let T : finite_coordinate_space p →ₗ[ZMod p] finite_coordinate_space p :=
    Finsupp.linearCombination (ZMod p) fun n => chart_coordinate_1 (chart_action_reindex g (indexed_coordinate_functional p n))
  have key : coordinate_chart_map ∘ₗ T = g.1.symm.toLinearMap.dualMap ∘ₗ coordinate_chart_map := linear_map_ext_on_coordinates fun n => by
    show chart_of_coordinates (T (e p n)) = chart_action_reindex g (chart_of_coordinates (e p n))
    have hT : T (e p n) = chart_coordinate_1 (chart_action_reindex g (indexed_coordinate_functional p n)) := by
      simp only [T, e, Finsupp.linearCombination_single, one_smul]
    rw [hT, chart_of_coordinates_inverse ((coordinate_functional_condition n).chart_action_reindex g), basis_eq_coordinate_functional]
  exact ⟨T, fun v => LinearMap.congr_fun key v⟩
theorem exists_nonnegative_prime_weights : ∃ τ : residue_linear_subgroup p →* residue_linear_subgroup p, ∀ g u, chart_action_reindex (τ g) (chart_of_coordinates u) = chart_of_coordinates (g.1 u) := by
  choose T hT using fun g : residue_linear_subgroup p => exists_linear_chart_action g
  have h_inj_39 : ∀ g v w, chart_of_coordinates v = chart_action_reindex g (chart_of_coordinates w) → T g w = v := fun g v w h =>
    chart_of_coordinates_injective ((hT g w).trans h.symm)
  have hmul : ∀ g h v, T (g * h) v = T g (T h v) := fun g h v =>
    h_inj_39 _ _ _ (by rw [hT, hT, chart_action_mul])
  have bounded_field_representation_one : ∀ v, T 1 v = v := fun v => h_inj_39 1 v v (LinearMap.ext fun _ => rfl)
  let E : residue_linear_subgroup p → (finite_coordinate_space p ≃ₗ[ZMod p] finite_coordinate_space p) := fun g => LinearEquiv.ofLinearMap (T g) (T g⁻¹)
    (LinearMap.ext fun v => by
      rw [LinearMap.comp_apply, ← hmul, mul_inv_cancel, bounded_field_representation_one, LinearMap.id_apply])
    (LinearMap.ext fun v => by
      rw [LinearMap.comp_apply, ← hmul, inv_mul_cancel, bounded_field_representation_one, LinearMap.id_apply])
  have hmem : ∀ g, E g ∈ residue_linear_subgroup p := fun g => by
    show ∀ᶠ n in atTop, T g (e p n) = e p n; filter_upwards [residue_linear_subgroup.eventually_fixed_coordinate_functional g] with n hn
    exact h_inj_39 _ _ _ (by rw [basis_eq_coordinate_functional, hn])
  refine ⟨{ toFun := fun g => ⟨E g, hmem g⟩
            map_one' := Subtype.ext (LinearEquiv.ext fun v => bounded_field_representation_one v)
            map_mul' := fun g h => Subtype.ext (LinearEquiv.ext fun v => hmul g h v) },
    fun g u => chart_reindex_eq_iff.2 fun w => ?_⟩
  show chart_of_coordinates (g.1 u) (T g w) = chart_of_coordinates u w
  rw [chart_of_coordinates_comm, hT, chart_action_reindex_apply, LinearEquiv.symm_apply_apply, chart_of_coordinates_comm]
def local_component_lifting (p : ℕ) [Fact p.Prime] : residue_linear_subgroup p →* residue_linear_subgroup p := exists_nonnegative_prime_weights.choose
theorem chart_of_coordinates_equivariant (g : residue_linear_subgroup p) (u) : chart_action_reindex (local_component_lifting p g) (chart_of_coordinates u) = chart_of_coordinates (g.1 u) :=
  exists_nonnegative_prime_weights.choose_spec g u
private theorem chart_of_coordinates_action (g : residue_linear_subgroup p) (v) : chart_of_coordinates ((local_component_lifting p g).1 v) = chart_action_reindex g (chart_of_coordinates v) := by
  refine LinearMap.ext fun w => ?_; have := chart_reindex_eq_iff.1 (chart_of_coordinates_equivariant g (g.1.symm w)) v
  rw [LinearEquiv.apply_symm_apply] at this; rw [chart_of_coordinates_comm, this, chart_of_coordinates_comm, chart_action_reindex_apply]
private theorem local_component_eq_to_real {g h : residue_linear_subgroup p} (H : ∀ n, chart_action_reindex g (indexed_coordinate_functional p n) = chart_of_coordinates (h.1 (e p n))) : local_component_lifting p
    g = h := by
  refine residue_linear_subgroup.linear_map_ext_on_coordinates fun n => chart_of_coordinates_injective ?_; rw [chart_of_coordinates_action, basis_eq_coordinate_functional, H]
theorem conjugate_matrix_action_involutive (g : residue_linear_subgroup p) : local_component_lifting p (local_component_lifting p g) = g := local_component_eq_to_real fun n => by rw [← basis_eq_coordinate_functional, chart_of_coordinates_equivariant]
theorem chart_coordinate_action (g : residue_linear_subgroup p) {φ} (h : etale_chart_condition p φ) : (local_component_lifting p g).1 (chart_coordinate_1 φ) = chart_coordinate_1 (chart_action_reindex g φ) :=
  chart_of_coordinates_injective (by rw [chart_of_coordinates_action, chart_of_coordinates_inverse h, chart_of_coordinates_inverse (h.chart_action_reindex g)])
theorem reindex_local_component (ι : ℕ ↪ ℕ) (g : residue_linear_subgroup p) : local_component_lifting p (exists_reindex_transcendence_basis p ι g) = exists_reindex_transcendence_basis p ι (local_component_lifting p g) := by
  refine local_component_eq_to_real fun n => ?_; by_cases hn : n ∈ Set.range ι
  · obtain ⟨k, rfl⟩ := hn
    rw [← reindex_coordinate_functional, chart_action_reindex_comm, ← reindex_basis, reindex_apply_rescale, chart_reindex, chart_of_coordinates_action, basis_eq_coordinate_functional]
  · rw [reindex_fixes_coordinate_outside_range ι g hn, reindex_fixes_basis_outside_range ι _ hn, basis_eq_coordinate_functional]
end Ari_102.PrimeLocalAnalysis
