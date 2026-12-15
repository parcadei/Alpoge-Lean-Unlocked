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
  if h : τ = 0 then 1
  else ((L 0).tor p D (Units.mk0 τ h))⁻¹ * distinguished_exponent_value L D w * (L 0).tor p D (Units.mk0 τ h)
def lie_weight_condition_of_integral_eigenvalues (ξ : WittVector p K) : (Moc_101 M)ˣ :=
  (List.ofFn fun j : Fin n =>
    residue_unit L D ((p : ZMod (p ^ n)) ^ (j : ℕ)) (ξ.coeff j ^ p ^ (n - 1 - j))).prod

theorem residue_unit_zero (w : ZMod (p ^ n)) : residue_unit L D w 0 = 1 := by simp [residue_unit]

theorem map_residue_unit {Φ : M.toint_102.Hom M'.toint_102} (h : Fin_101.is_measure_preserving Φ) (w : ZMod (p ^ n)) (τ : K) :
    Units.map (loc_106 Φ).toMonoidHom (residue_unit L D w τ) = residue_unit (fun z => (L z).map h) D w τ := by
  simp only [residue_unit, distinguished_exponent_value]
  split_ifs <;> simp only [map_mul, map_inv, map_one, Sig_100.map_104 _ h]

private def local_transfer_subalgebra : Subalgebra K (Moc_101 M) where
  carrier := {x | (∀ φ, (∀ z, (L z).com_120 φ) → Commute φ x) ∧ ∀ T, (∀ z, (L z).filtration_pair_compatible_1 T) → Stab x T}
  mul_mem' hx hy :=
    ⟨fun φ h => (hx.1 φ h).mul_right (hy.1 φ h), fun T h => (hx.2 T h).mul (hy.2 T h)⟩
  add_mem' hx hy :=
    ⟨fun φ h => (hx.1 φ h).add_right (hy.1 φ h), fun T h => (hx.2 T h).add (hy.2 T h)⟩
  algebraMap_mem' a := ⟨fun φ _ => Algebra.commute_algebraMap_right a φ, fun T _ => by
    rw [Algebra.algebraMap_eq_smul_one]
    exact (Stab.tendsto_of_flat_valuation_transfer T).smul a⟩

private theorem binary_eval_mem (z : ZMod (p ^ n)) (f : ℝ → K) : (L z).fif_100 f ∈ local_transfer_subalgebra L :=
  ⟨fun φ h => (h z f).symm, fun T h => Sig_100.sta_104 (h z) f⟩

private theorem mem_transfer_of_corners {G : SquareSummableGrading M} (hπ : ∀ a, G.π a ∈ local_transfer_subalgebra L) (x : Moc_101 M)
    (h : ∀ a b, G.π a * x * G.π b ∈ local_transfer_subalgebra L) : x ∈ local_transfer_subalgebra L := by
  refine ⟨fun φ hφ => IntegerSetLimit.eq_of_projection_mul_eq G fun a b => ?_,
    fun T hT => G.stable_of_stable_blocks_1 fun a b => (h a b).2 T hT⟩
  have ha := ((hπ a).1 φ hφ).eq
  have hb := ((hπ b).1 φ hφ).eq
  calc G.π a * (φ * x) * G.π b = φ * (G.π a * x * G.π b) := by
        rw [← mul_assoc, ← ha]; simp only [mul_assoc]
    _ = G.π a * x * G.π b * φ := ((h a b).1 φ hφ).eq
    _ = G.π a * (x * φ) * G.π b := by rw [mul_assoc _ _ φ, ← hb]; simp only [mul_assoc]

variable [Fact p.Prime]

private theorem exists_residue_unit_support (hL : ∀ z, (L z).exi_145 = (L 0).exi_145) :
    ∃ G : SquareSummableGrading M, (∀ i, G.π i = (L 0).thi_100 p D i) ∧ ∀ (w : ZMod (p ^ n)) (j : Fin n),
      (∃ c, FiniteSupportFamilies.GradedPowerSeriesAction G (local_transfer_subalgebra L) (fun τ => (residue_unit L D w (τ j)).1) c) ∧
      ∃ c, FiniteSupportFamilies.GradedPowerSeriesAction G (local_transfer_subalgebra L) (fun τ => (residue_unit L D w (τ j))⁻¹.1) c := by
  obtain ⟨G, hπ, pairing_neg_left, -, hlt⟩ := (L 0).exi_147 (Fact.out : p.Prime).ne_zero D
  have hA a : G.π a ∈ local_transfer_subalgebra L := hπ a ▸ binary_eval_mem L 0 _
  have tor (t : Kˣ) : ((L 0).tor p D t).1 = G.fif_100 fun i => (t : K) ^ i := (pairing_neg_left _).symm
  have exists_etale_chart_auxiliary (v : (Moc_101 M)ˣ) (g : K → (Moc_101 M)ˣ) (symmetric_shear_conjugation : g 0 = 1)
      (gt : ∀ t (ht : t ≠ 0),
        g t = ((L 0).tor p D (Units.mk0 t ht))⁻¹ * v * (L 0).tor p D (Units.mk0 t ht))
      (wed_100 : v.1 ∈ local_transfer_subalgebra L) (up : ∀ a b, b < a → G.π a * v.1 * G.π b = 0)
      (diag : ∀ a, G.π a * v.1 * G.π a = G.π a) (j : Fin n) :
      ∃ c, FiniteSupportFamilies.GradedPowerSeriesAction G (local_transfer_subalgebra L) (fun τ => (g (τ j)).1) c :=
    FiniteSupportFamilies.upper_triangular_diagonal_identity (f := fun t => (g t).1) (mem_transfer_of_corners L hA) hA wed_100 up diag
      (fun t a b => by
      by_cases ht : t = 0
      · subst ht
        rw [symmetric_shear_conjugation, Units.val_one]
        exact FiniteSupportFamilies.graded_identity_block up diag a b
      · rw [gt t ht, Units.val_mul, Units.val_mul, ← map_inv, tor, tor]
        simpa using FiniteSupportFamilies.graded_conjugation_block up ht a b) j
  refine ⟨G, hπ, fun w j => ?_⟩
  obtain ⟨G', -, weighted_product_neg_right, -, hlt'⟩ := (L (w * 2⁻¹)).exi_147 (Fact.out : p.Prime).ne_zero D
  have hh i : G'.weight_lt_of_boundary_bound i = G.weight_lt_of_boundary_bound i := by rw [hlt, hlt', hL]
  let s : ℤ → K := fun i => (-1) ^ i
  have is_semisimple_ad_of_commuting a : s a * s a = 1 := by simp [s, ← mul_zpow]
  have e : (distinguished_exponent_value L D w).1 = G'.fif_100 s * G.fif_100 s := by rw [distinguished_exponent_value, Units.val_mul, tor, Sig_100.tor_fst, weighted_product_neg_right]; rfl
  have e' : (distinguished_exponent_value L D w)⁻¹.1 = G.fif_100 s * G'.fif_100 s := by
    rw [distinguished_exponent_value, mul_inv_rev, ← map_inv, ← map_inv, inv_neg_one, Units.val_mul, tor, Sig_100.tor_fst, weighted_product_neg_right]
    rfl
  have m1 : G.fif_100 s ∈ local_transfer_subalgebra L := pairing_neg_left s ▸ binary_eval_mem L 0 _
  have dot_product_singleton_words : G'.fif_100 s ∈ local_transfer_subalgebra L := weighted_product_neg_right s ▸ binary_eval_mem L _ _
  have eval_sum_elim_eq_algebra_map_mul a b : G.π a * (G'.fif_100 s * G.fif_100 s) * G.π b = s b • (G.π a * G'.fif_100 s * G.π b) := by
    rw [← mul_assoc, mul_assoc _ (G.fif_100 s), G.spectral_sum_mul_projection, mul_smul_comm]
  have eval_sum_elim_eq_mul a b : G.π a * (G.fif_100 s * G'.fif_100 s) * G.π b = s a • (G.π a * G'.fif_100 s * G.π b) := by
    rw [← mul_assoc, G.projection_mul_spectral_sum, smul_mul_assoc, smul_mul_assoc]
  have d a : s a • (G.π a * G'.fif_100 s * G.π a) = G.π a := by
    rw [FiniteSupportFamilies.projection_sum_projection hh, smul_smul, is_semisimple_ad_of_commuting, one_smul]
  exact ⟨exists_etale_chart_auxiliary _ _ (residue_unit_zero L D w) (fun t ht => by simp [residue_unit, ht]) (e ▸ mul_mem dot_product_singleton_words m1)
      (fun a b hab => by rw [e, eval_sum_elim_eq_algebra_map_mul, FiniteSupportFamilies.projection_mul_map_mul_projection_eq_zero hh s hab, _root_.smul_zero])
      (fun a => by rw [e, eval_sum_elim_eq_algebra_map_mul, d]) j,
    exists_etale_chart_auxiliary _ (fun t => (residue_unit L D w t)⁻¹) (by simp [residue_unit_zero]) (fun t ht => by simp [residue_unit, ht, mul_assoc])
      (e' ▸ mul_mem m1 dot_product_singleton_words)
      (fun a b hab => by rw [e', eval_sum_elim_eq_mul, FiniteSupportFamilies.projection_mul_map_mul_projection_eq_zero hh s hab, _root_.smul_zero])
      (fun a => by rw [e', eval_sum_elim_eq_mul, d]) j⟩

omit [Fact p.Prime] in
private theorem graded_power_series_action_transfer {N : Sig_100 M} {G : SquareSummableGrading M} (π : ∀ i, G.π i = N.thi_100 p D i)
    {A : Subalgebra K (Moc_101 M)}
    {F : (Fin n → K) → Moc_101 M} {c : MvPowerSeries (Fin n) (Moc_101 M)} (h : FiniteSupportFamilies.GradedPowerSeriesAction G A F c)
    {f : WittVector p K → Moc_101 M} (hf : ∀ ξ, f ξ = F fun j => ξ.coeff j ^ p ^ (n - 1 - j)) :
    GradedWittAction N D f fun I => MvPowerSeries.coeff I c :=
  ⟨h.zero, fun I a => by simpa [π] using h.deg I a,
    fun ξ a b hab => by rw [hf, ← π, ← π]; exact h.up _ a b hab,
    fun ξ a k => by
      rw [hf, ← π, ← π, h.poly, FiniteSupportFamilies.hom, Finset.sum_mul]
      simp only [smul_mul_assoc, witt_coordinate_coefficient]⟩

theorem lie_weight_zero : lie_weight_condition_of_integral_eigenvalues L D 0 = 1 := List.prod_eq_one fun x hx => by
  obtain ⟨j, rfl⟩ := List.mem_ofFn.1 hx
  rw [WittVector.zero_coeff, zero_pow (pow_ne_zero _ (Fact.out : p.Prime).ne_zero), residue_unit_zero]
set_option linter.unusedSectionVars false in
theorem lie_weight_condition_eq_coordinates {ξ coordinate_values : WittVector p K} (h : ∀ j < n, ξ.coeff j = coordinate_values.coeff j) :
    lie_weight_condition_of_integral_eigenvalues L D ξ = lie_weight_condition_of_integral_eigenvalues L D coordinate_values := by
  simp only [lie_weight_condition_of_integral_eigenvalues, fun j : Fin n => h j j.2]
set_option linter.unusedSectionVars false in
theorem map_lie_weight_condition {Φ : M.toint_102.Hom M'.toint_102} (h : Fin_101.is_measure_preserving Φ) (ξ : WittVector p K) :
    Units.map (loc_106 Φ).toMonoidHom (lie_weight_condition_of_integral_eigenvalues L D ξ) = lie_weight_condition_of_integral_eigenvalues (fun z => (L z).map h) D ξ := by
  simp only [lie_weight_condition_of_integral_eigenvalues, map_list_prod, List.map_ofFn, Function.comp_def, map_residue_unit L D h]
theorem exists_bounded_automorphy_factor (hL : ∀ z, (L z).exi_145 = (L 0).exi_145) : ∃ co homogeneous_coeff_of_weighted_homogeneous : (Fin n →₀ ℕ) → Moc_101 M,
    GradedWittAction (L 0) D (fun ξ => (lie_weight_condition_of_integral_eigenvalues L D ξ).1) co ∧ GradedWittAction (L 0) D (fun ξ => (lie_weight_condition_of_integral_eigenvalues L D ξ)⁻¹.1) homogeneous_coeff_of_weighted_homogeneous ∧
    (∀ φ, (∀ z, (L z).com_120 φ) →
      (∀ ξ, Commute φ (lie_weight_condition_of_integral_eigenvalues L D ξ).1) ∧ ∀ I, Commute φ (co I) ∧ Commute φ (homogeneous_coeff_of_weighted_homogeneous I)) ∧
    ∀ T, (∀ z, (L z).filtration_pair_compatible_1 T) →
      (∀ ξ, Stab (lie_weight_condition_of_integral_eigenvalues L D ξ).1 T ∧ Stab (lie_weight_condition_of_integral_eigenvalues L D ξ)⁻¹.1 T) ∧
        ∀ I, Stab (co I) T ∧ Stab (homogeneous_coeff_of_weighted_homogeneous I) T := by
  obtain ⟨G, hπ, h_loc_20671⟩ := exists_residue_unit_support L D hL
  have val (l : List (Moc_101 M)ˣ) : (l.prod : Moc_101 M) = (l.map (↑)).prod :=
    map_list_prod (Units.coeHom _) l
  obtain ⟨c, hc⟩ : ∃ c, FiniteSupportFamilies.GradedPowerSeriesAction G (local_transfer_subalgebra L)
      (fun τ => (List.ofFn fun j : Fin n =>
        residue_unit L D ((p : ZMod (p ^ n)) ^ (j : ℕ)) (τ j)).prod.1) c := by
    convert FiniteSupportFamilies.graded_action_list_prod (List.ofFn fun j : Fin n => fun τ : Fin n → K =>
      (residue_unit L D ((p : ZMod (p ^ n)) ^ (j : ℕ)) (τ j)).1) fun f hf => ?_ using 3
    · funext τ
      rw [val, Pi.list_prod_apply, List.map_ofFn, List.map_ofFn]
      rfl
    · obtain ⟨j, rfl⟩ := List.mem_ofFn.1 hf
      exact (h_loc_20671 _ j).1
  obtain ⟨c', hc'⟩ : ∃ c, FiniteSupportFamilies.GradedPowerSeriesAction G (local_transfer_subalgebra L)
      (fun τ => (List.ofFn fun j : Fin n =>
        residue_unit L D ((p : ZMod (p ^ n)) ^ (j : ℕ)) (τ j)).prod⁻¹.1) c := by
    convert FiniteSupportFamilies.graded_action_list_prod (List.ofFn fun j : Fin n => fun τ : Fin n → K =>
      (residue_unit L D ((p : ZMod (p ^ n)) ^ (j : ℕ)) (τ j))⁻¹.1).reverse fun f hf => ?_ using 3
    · funext τ
      simp only [List.prod_inv_reverse, val, Pi.list_prod_apply, List.map_reverse, List.map_ofFn]
      rfl
    · obtain ⟨j, rfl⟩ := List.mem_ofFn.1 (List.mem_reverse.1 hf)
      exact (h_loc_20671 _ j).2
  exact ⟨_, _, graded_power_series_action_transfer D hπ hc fun _ => rfl, graded_power_series_action_transfer D hπ hc' fun _ => rfl, fun φ hφ =>
    ⟨fun ξ => (hc.mem _).1 φ hφ, fun I => ⟨(hc.coeff_mem I).1 φ hφ, (hc'.coeff_mem I).1 φ hφ⟩⟩,
    fun T hT => ⟨fun ξ => ⟨(hc.mem _).2 T hT, (hc'.mem _).2 T hT⟩,
      fun I => ⟨(hc.coeff_mem I).2 T hT, (hc'.coeff_mem I).2 T hT⟩⟩⟩

end Ari_102.Pri_101
