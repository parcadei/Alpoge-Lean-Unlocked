module

public import P.ArithmeticFunctionFamilyOfIntertwining_M61352
import P.TendstoOfFlatValuationTransfer_M01316

@[expose] public section

open MeasureTheory Filter Topology
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace Ari_102.Pri_101
open MetricCone Ari_102.PrimeLocalAnalysis
variable {K : Type} [Field K] {M M' : Fin_101.{0} K} {p n : ℕ} (L : ZMod (p ^ n) → Sig_100 M) (D : ℕ)

def distinguished_exponent_value (w : ZMod (p ^ n)) : (Moc_101 M)ˣ := (L (w * 2⁻¹)).tor p D (-1) * (L 0).tor p D (-1)
open Classical in
def residue_unit (w : ZMod (p ^ n)) (τ : K) : (Moc_101 M)ˣ :=
  if h : τ = 0 then 1 else ((L 0).tor p D (Units.mk0 τ h))⁻¹ * distinguished_exponent_value L D w * (L 0).tor p D (Units.mk0 τ h)
def lie_weight_condition_of_integral_eigenvalues (ξ : WittVector p K) : (Moc_101 M)ˣ :=
  (List.ofFn fun j : Fin n => residue_unit L D ((p : ZMod (p ^ n)) ^ (j : ℕ)) (ξ.coeff j ^ p ^ (n - 1 - j))).prod

theorem residue_unit_zero (w : ZMod (p ^ n)) : residue_unit L D w 0 = 1 := dite_eq_left rfl

theorem map_residue_unit {Φ : M.toint_102.Hom M'.toint_102} (h : Fin_101.is_measure_preserving Φ) (w : ZMod (p ^ n)) (τ : K) :
    Units.map (loc_106 Φ).toMonoidHom (residue_unit L D w τ) = residue_unit (fun z => (L z).map h) D w τ := by
  unfold residue_unit distinguished_exponent_value
  split_ifs
  · exact map_one _
  · simp only [map_mul, map_inv, Sig_100.map_104 _ h]

private def local_transfer_subalgebra : Subalgebra K (Moc_101 M) where
  carrier := {x | (∀ φ, (∀ z, (L z).com_120 φ) → Commute φ x) ∧ ∀ T, (∀ z, (L z).filtration_pair_compatible_1 T) → Stab x T}
  mul_mem' hx hy := ⟨fun φ h => (hx.1 φ h).mul_right (hy.1 φ h), fun T h => (hx.2 T h).mul (hy.2 T h)⟩
  add_mem' hx hy := ⟨fun φ h => (hx.1 φ h).add_right (hy.1 φ h), fun T h => (hx.2 T h).add (hy.2 T h)⟩
  algebraMap_mem' a := ⟨fun φ _ => Algebra.commute_algebraMap_right a φ, fun T _ => by
    rw [Algebra.algebraMap_eq_smul_one]
    exact (Stab.tendsto_of_flat_valuation_transfer T).smul a⟩

private theorem binary_eval_mem (z : ZMod (p ^ n)) (f : ℝ → K) : (L z).fif_100 f ∈ local_transfer_subalgebra L :=
  ⟨fun _ h => (h z f).symm, fun _ h => Sig_100.sta_104 (h z) f⟩

private theorem mem_transfer_of_corners {G : SquareSummableGrading M} (hπ : ∀ a, G.π a ∈ local_transfer_subalgebra L) (x : Moc_101 M)
    (h : ∀ a b, G.π a * x * G.π b ∈ local_transfer_subalgebra L) : x ∈ local_transfer_subalgebra L := by
  refine ⟨fun φ hφ => IntegerSetLimit.eq_of_projection_mul_eq G fun a b => ?_, fun T hT => G.stable_of_stable_blocks_1 fun a b => (h a b).2 T hT⟩
  calc G.π a * (φ * x) * G.π b = φ * (G.π a * x * G.π b) := by
        rw [← mul_assoc, ← ((hπ a).1 φ hφ).eq, mul_assoc φ, mul_assoc φ]
    _ = G.π a * (x * φ) * G.π b := by
        rw [((h a b).1 φ hφ).eq, mul_assoc _ _ φ, ← ((hπ b).1 φ hφ).eq, ← mul_assoc, mul_assoc _ x]

variable [Fact p.Prime]

private theorem exists_residue_unit_support (hL : ∀ z, (L z).exi_145 = (L 0).exi_145) : ∃ G : SquareSummableGrading M, (∀ i, G.π i = (L 0).thi_100 p D i) ∧
    ∀ (w : ZMod (p ^ n)) (j : Fin n), (∃ c, FiniteSupportFamilies.GradedPowerSeriesAction G (local_transfer_subalgebra L) (fun τ => (residue_unit L D w (τ j)).1) c) ∧
      ∃ c, FiniteSupportFamilies.GradedPowerSeriesAction G (local_transfer_subalgebra L) (fun τ => (residue_unit L D w (τ j))⁻¹.1) c := by
  have hp : p ≠ 0 := (Fact.out : p.Prime).ne_zero
  obtain ⟨G, π, fn, -, lt⟩ := (L 0).exi_147 hp D
  refine ⟨G, π, fun w j => ?_⟩
  obtain ⟨G', -, section_coordinate_bound, -, lt_one_of_mul_lt_1⟩ := (L (w * 2⁻¹)).exi_147 hp D
  have sta_101 : ∀ i, G'.weight_lt_of_boundary_bound i = G.weight_lt_of_boundary_bound i := fun i => by rw [lt, lt_one_of_mul_lt_1, hL]
  have hπ : ∀ a, G.π a ∈ local_transfer_subalgebra L := fun a => π a ▸ binary_eval_mem L 0 _
  have tor : ∀ t : Kˣ, ((L 0).tor p D t).1 = G.fif_100 fun i => (t : K) ^ i := fun t => (fn _).symm
  have exists_etale_chart_auxiliary : ∀ (u : (Moc_101 M)ˣ) (f : K → (Moc_101 M)ˣ), u.1 ∈ local_transfer_subalgebra L → (∀ a b, b < a → G.π a * u.1 * G.π b = 0) →
      (∀ a, G.π a * u.1 * G.π a = G.π a) → f 0 = 1 →
      (∀ t (h : t ≠ 0), f t = ((L 0).tor p D (Units.mk0 t h))⁻¹ * u * (L 0).tor p D (Units.mk0 t h)) →
      ∃ c, FiniteSupportFamilies.GradedPowerSeriesAction G (local_transfer_subalgebra L) (fun τ => (f (τ j)).1) c := fun u f mem up diag f₀ f₁ => by
    refine FiniteSupportFamilies.upper_triangular_diagonal_identity (f := fun t => (f t).1) (mem_transfer_of_corners L hπ) hπ mem up diag (fun t a b => ?_) j
    rcases eq_or_ne t 0 with rfl | ht
    · rw [f₀]
      exact FiniteSupportFamilies.graded_identity_block up diag a b
    · rw [f₁ t ht, ← map_inv, Units.val_mul, Units.val_mul, tor, tor, Units.val_inv_eq_inv_val]
      exact FiniteSupportFamilies.graded_conjugation_block up ht a b
  let s : ℤ → K := fun i => ((-1 : Kˣ) : K) ^ i
  have is_semisimple_ad_of_commuting : ∀ i, s i * s i = 1 := fun i => by simp [s, ← mul_zpow]
  have h_loc_17995 : ((L 0).tor p D (-1)).1 = G.fif_100 s := by simp only [tor, s]
  have h_loc_22835 : ((L (w * 2⁻¹)).tor p D (-1)).1 = G'.fif_100 s := by
    simp only [Sig_100.tor_fst, section_coordinate_bound, s]
  have val : (distinguished_exponent_value L D w).1 = G'.fif_100 s * G.fif_100 s := by rw [distinguished_exponent_value, Units.val_mul, h_loc_17995, h_loc_22835]
  have val' : (distinguished_exponent_value L D w)⁻¹.1 = G.fif_100 s * G'.fif_100 s := by
    rw [distinguished_exponent_value, mul_inv_rev, ← map_inv, ← map_inv, inv_neg_one, Units.val_mul, h_loc_17995, h_loc_22835]
  have mem₀ : G.fif_100 s ∈ local_transfer_subalgebra L := fn s ▸ binary_eval_mem L 0 _
  have mem₁ : G'.fif_100 s ∈ local_transfer_subalgebra L := section_coordinate_bound s ▸ binary_eval_mem L _ _
  have block : ∀ a b, G.π a * (distinguished_exponent_value L D w).1 * G.π b = s b • (G.π a * G'.fif_100 s * G.π b) := fun a b => by
    rw [val, ← mul_assoc, mul_assoc _ (G.fif_100 s), G.spectral_sum_mul_projection, mul_smul_comm]
  have h_loc_17886 : ∀ a b, G.π a * (distinguished_exponent_value L D w)⁻¹.1 * G.π b = s a • (G.π a * G'.fif_100 s * G.π b) := fun a b => by
    rw [val', ← mul_assoc, G.projection_mul_spectral_sum, smul_mul_assoc, smul_mul_assoc]
  constructor
  · refine exists_etale_chart_auxiliary (distinguished_exponent_value L D w) (residue_unit L D w) (val ▸ mul_mem mem₁ mem₀) (fun a b h => ?_) (fun a => ?_) (residue_unit_zero L D w)
      fun t ht => dite_eq_right ht
    · rw [block, FiniteSupportFamilies.projection_mul_map_mul_projection_eq_zero sta_101 s h, _root_.smul_zero]
    · rw [block, FiniteSupportFamilies.projection_sum_projection sta_101, smul_smul, is_semisimple_ad_of_commuting, one_smul]
  · refine exists_etale_chart_auxiliary (distinguished_exponent_value L D w)⁻¹ (fun t => (residue_unit L D w t)⁻¹) (val' ▸ mul_mem mem₀ mem₁) (fun a b h => ?_) (fun a => ?_)
      (by rw [residue_unit_zero, inv_one]) fun t ht => ?_
    · rw [h_loc_17886, FiniteSupportFamilies.projection_mul_map_mul_projection_eq_zero sta_101 s h, _root_.smul_zero]
    · rw [h_loc_17886, FiniteSupportFamilies.projection_sum_projection sta_101, smul_smul, is_semisimple_ad_of_commuting, one_smul]
    · rw [residue_unit, dite_eq_right ht, mul_inv_rev, mul_inv_rev, inv_inv, mul_assoc]

omit [Fact p.Prime] in
private theorem graded_power_series_action_transfer {N : Sig_100 M} {G : SquareSummableGrading M} (π : ∀ i, G.π i = N.thi_100 p D i) {A : Subalgebra K (Moc_101 M)}
    {F : (Fin n → K) → Moc_101 M} {c : MvPowerSeries (Fin n) (Moc_101 M)} (h : FiniteSupportFamilies.GradedPowerSeriesAction G A F c)
    {f : WittVector p K → Moc_101 M} (hf : ∀ ξ, f ξ = F fun j => ξ.coeff j ^ p ^ (n - 1 - j)) :
    GradedWittAction N D f fun I => MvPowerSeries.coeff I c where
  zero := h.zero
  deg I a := by simpa only [π] using h.deg I a
  up ξ a b hab := by simpa only [π, hf] using h.up _ a b hab
  poly ξ a k := by
    simpa only [π, hf, FiniteSupportFamilies.hom, Finset.sum_mul, smul_mul_assoc, witt_coordinate_coefficient] using h.poly _ a k

theorem lie_weight_zero : lie_weight_condition_of_integral_eigenvalues L D 0 = 1 := by
  refine List.prod_eq_one fun u hu => ?_
  obtain ⟨j, rfl⟩ := List.mem_ofFn.1 hu
  rw [WittVector.zero_coeff, zero_pow (pow_ne_zero _ (Fact.out : p.Prime).ne_zero), residue_unit_zero]
set_option linter.unusedSectionVars false in
theorem lie_weight_condition_eq_coordinates {ξ coordinate_values : WittVector p K} (h : ∀ j < n, ξ.coeff j = coordinate_values.coeff j) : lie_weight_condition_of_integral_eigenvalues L D ξ = lie_weight_condition_of_integral_eigenvalues L D coordinate_values :=
  congrArg (fun f => (List.ofFn f).prod) (funext fun j => by rw [h j j.2])
set_option linter.unusedSectionVars false in
theorem map_lie_weight_condition {Φ : M.toint_102.Hom M'.toint_102} (h : Fin_101.is_measure_preserving Φ) (ξ : WittVector p K) :
    Units.map (loc_106 Φ).toMonoidHom (lie_weight_condition_of_integral_eigenvalues L D ξ) = lie_weight_condition_of_integral_eigenvalues (fun z => (L z).map h) D ξ := by
  rw [lie_weight_condition_of_integral_eigenvalues, lie_weight_condition_of_integral_eigenvalues, map_list_prod, List.map_ofFn]
  exact congrArg (fun f => (List.ofFn f).prod) (funext fun j => map_residue_unit L D h _ _)
theorem exists_bounded_automorphy_factor (hL : ∀ z, (L z).exi_145 = (L 0).exi_145) : ∃ co homogeneous_coeff_of_weighted_homogeneous : (Fin n →₀ ℕ) → Moc_101 M,
    GradedWittAction (L 0) D (fun ξ => (lie_weight_condition_of_integral_eigenvalues L D ξ).1) co ∧ GradedWittAction (L 0) D (fun ξ => (lie_weight_condition_of_integral_eigenvalues L D ξ)⁻¹.1) homogeneous_coeff_of_weighted_homogeneous ∧
    (∀ φ, (∀ z, (L z).com_120 φ) → (∀ ξ, Commute φ (lie_weight_condition_of_integral_eigenvalues L D ξ).1) ∧ ∀ I, Commute φ (co I) ∧ Commute φ (homogeneous_coeff_of_weighted_homogeneous I)) ∧
    ∀ T, (∀ z, (L z).filtration_pair_compatible_1 T) →
      (∀ ξ, Stab (lie_weight_condition_of_integral_eigenvalues L D ξ).1 T ∧ Stab (lie_weight_condition_of_integral_eigenvalues L D ξ)⁻¹.1 T) ∧ ∀ I, Stab (co I) T ∧ Stab (homogeneous_coeff_of_weighted_homogeneous I) T := by
  obtain ⟨G, π, exists_etale_chart_auxiliary⟩ := exists_residue_unit_support L D hL
  let l := List.ofFn fun (j : Fin n) (τ : Fin n → K) => (residue_unit L D ((p : ZMod (p ^ n)) ^ (j : ℕ)) (τ j)).1
  let l' := List.ofFn fun (j : Fin n) (τ : Fin n → K) => (residue_unit L D ((p : ZMod (p ^ n)) ^ (j : ℕ)) (τ j))⁻¹.1
  obtain ⟨c, hc⟩ := FiniteSupportFamilies.graded_action_list_prod (G := G) (A := local_transfer_subalgebra L) l fun f hf => by
    obtain ⟨j, rfl⟩ := List.mem_ofFn.1 hf
    exact (exists_etale_chart_auxiliary _ j).1
  obtain ⟨c', hc'⟩ := FiniteSupportFamilies.graded_action_list_prod (G := G) (A := local_transfer_subalgebra L) l'.reverse fun f hf => by
    obtain ⟨j, rfl⟩ := List.mem_ofFn.1 (List.mem_reverse.1 hf)
    exact (exists_etale_chart_auxiliary _ j).2
  have val : ∀ ξ, (lie_weight_condition_of_integral_eigenvalues L D ξ).1 = l.prod fun j => ξ.coeff j ^ p ^ (n - 1 - j) := fun ξ => by
    rw [lie_weight_condition_of_integral_eigenvalues, ← Units.coeHom_apply, map_list_prod, Pi.list_prod_apply, List.map_ofFn, List.map_ofFn]
    rfl
  have val' : ∀ ξ, (lie_weight_condition_of_integral_eigenvalues L D ξ)⁻¹.1 = l'.reverse.prod fun j => ξ.coeff j ^ p ^ (n - 1 - j) := fun ξ => by
    rw [lie_weight_condition_of_integral_eigenvalues, List.prod_inv_reverse, ← Units.coeHom_apply, map_list_prod, Pi.list_prod_apply, List.map_reverse,
      List.map_reverse, List.map_ofFn, List.map_ofFn, List.map_ofFn]
    rfl
  refine ⟨_, _, graded_power_series_action_transfer D π hc val, graded_power_series_action_transfer D π hc' val', fun φ hφ => ⟨fun ξ => ?_, fun I => ?_⟩,
    fun T hT => ⟨fun ξ => ?_, fun I => ?_⟩⟩
  · exact val ξ ▸ (hc.mem _).1 φ hφ
  · exact ⟨(hc.coeff_mem I).1 φ hφ, (hc'.coeff_mem I).1 φ hφ⟩
  · exact ⟨val ξ ▸ (hc.mem _).2 T hT, val' ξ ▸ (hc'.mem _).2 T hT⟩
  · exact ⟨(hc.coeff_mem I).2 T hT, (hc'.coeff_mem I).2 T hT⟩

end Ari_102.Pri_101
