module

public import P.FgAdjoinAndIsTranscendenceBasis_M41338
public import P.IsComplStepNeg_M55099
public import P.ExistsBoundedIntegralRealization_M33384

@[expose] public section

open MeasureTheory Filter Topology
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace Ari_102.Pri_101
open MetricCone Ari_102.PrimeLocalAnalysis

section Lattice
variable {L : Type*} [CompleteValuedLattice L]

def SquareCornerBounds (x y : Mri_100 L) (c : ℝ) : Prop := (∀ a, x.step a ≤ y.step (a - c)) ∧ ∀ a, y.step a ≤ x.step (a - c)

def lattice_automorphism_subgroup (L : Type*) [CompleteValuedLattice L] : Subgroup (L ≃o L) where
  carrier := {e | ∀ a, val (e a) = val a}
  mul_mem' {e f} he hf a := (he _).trans (hf a)
  one_mem' _ := rfl
  inv_mem' {e} he a := by rw [← he (e⁻¹ a)]; exact congrArg val (e.apply_symm_apply a)

instance : MulAction (lattice_automorphism_subgroup L) (Mri_100 L) where
  smul e x := Mri_100.ultraproduct_order_hom_transfer ⟨e.1, e.1.monotone⟩ e.2 e.1.map_top x
  one_smul _ := rfl
  mul_smul _ _ _ := rfl

@[simp] theorem lattice_automorphism_subgroup.smul_step_bounds (e : lattice_automorphism_subgroup L) (x : Mri_100 L) (a : ℝ) : (e • x).step a = e.1 (x.step a) := rfl
theorem lattice_automorphism_subgroup.smul_metric_cone_box (e : lattice_automorphism_subgroup L) (x y : Mri_100 L) : e • (x ⊞₂ y) = e • x ⊞₂ e • y :=
  Mri_100.transfer_binary_sum ⟨e.1, e.1.monotone⟩ e.2 e.1.map_top e.1.map_inf x y
theorem lattice_automorphism_subgroup.bilinear_form_smul_invariant (e : lattice_automorphism_subgroup L) (x y : Mri_100 L) : matrix_family_bilinear_form (e • x) (e • y) = matrix_family_bilinear_form x y :=
  Mri_100.bilinear_form_transfer ⟨e.1, e.1.monotone⟩ e.2 e.1.map_top e.1.map_inf x y
theorem lattice_automorphism_subgroup.smul_residual (e : lattice_automorphism_subgroup L) (S : L) : e • Mri_100.algebraic_independent_of_adjoin_eq_top S = Mri_100.algebraic_independent_of_adjoin_eq_top (e.1 S) :=
  Mri_100.residual_map_apply ⟨e.1, e.1.monotone⟩ e.2 e.1.map_top S
theorem lattice_automorphism_subgroup.the_104 (e : lattice_automorphism_subgroup L) {x x' y : Mri_100 L} (h : Mri_100.weighted_witt_matrix_condition x x' y) :
    Mri_100.weighted_witt_matrix_condition (e • x) (e • x') (e • y) := fun a => by
  have local_derivation_defect_le := h a
  rwa [Mri_100.filtration_pair_compatible_1, ← bilinear_form_smul_invariant e, ← bilinear_form_smul_invariant e (Mri_100.algebraic_independent_of_adjoin_eq_top _) x', smul_residual] at local_derivation_defect_le

theorem map_filtration_sum_le {f : L → L} (mono : Monotone f) (sup : ∀ A : ℝ → L, f (⨆ a, A a) = ⨆ a, f (A a))
    {x y x' y' : Mri_100 L} {c c' : ℝ} (h : ∀ a, f (x.step a) ≤ y.step (a - c))
    (h' : ∀ a, f (x'.step a) ≤ y'.step (a - c')) (a : ℝ) :
    f ((x ⊞₂ x').step a) ≤ (y ⊞₂ y').step (a - (c + c')) := by
  rw [Mri_100.sum_step_eq_finset_sup, Mri_100.sum_step_eq_finset_sup]
  refine le_iInf₂ fun b hb => ?_
  have lt : b + (c + c') ∈ Set.Iio a := lt_sub_iff_add_lt.1 hb
  refine (mono (iInf₂_le (b + (c + c')) lt)).trans ?_
  rw [sup]
  refine iSup_le fun t => le_iSup_of_le (t - c) ((mono.map_inf_le _ _).trans (inf_le_inf (h t) ?_))
  exact (h' _).trans_eq (congrArg y'.step (by ring))

namespace SquareCornerBounds
variable {x y z x' y' : Mri_100 L} {c c' : ℝ}
theorem exists_root_reflection_matrix (x : Mri_100 L) (hc : 0 ≤ c) : SquareCornerBounds x x c :=
  ⟨fun _ => x.anti (sub_le_self _ hc), fun _ => x.anti (sub_le_self _ hc)⟩
theorem symm (h : SquareCornerBounds x y c) : SquareCornerBounds y x c := ⟨h.2, h.1⟩
theorem trans (h : SquareCornerBounds x y c) (h' : SquareCornerBounds y z c') : SquareCornerBounds x z (c + c') :=
  ⟨fun a => (h.1 a).trans ((h'.1 _).trans_eq (by rw [sub_sub])),
    fun a => (h'.2 a).trans ((h.2 _).trans_eq (by rw [sub_sub, add_comm]))⟩
theorem mono (h : SquareCornerBounds x y c) (hc : c ≤ c') : SquareCornerBounds x y c' :=
  ⟨fun a => (h.1 a).trans (y.anti (sub_le_sub_left hc a)), fun a => (h.2 a).trans (x.anti (sub_le_sub_left hc a))⟩
theorem smul (e : lattice_automorphism_subgroup L) (h : SquareCornerBounds x y c) : SquareCornerBounds (e • x) (e • y) c :=
  ⟨fun a => e.1.monotone (h.1 a), fun a => e.1.monotone (h.2 a)⟩
theorem box (h : SquareCornerBounds x y c) (h' : SquareCornerBounds x' y' c') : SquareCornerBounds (x ⊞₂ x') (y ⊞₂ y') (c + c') :=
  ⟨map_filtration_sum_le monotone_id (fun _ => rfl) h.1 h'.1, map_filtration_sum_le monotone_id (fun _ => rfl) h.2 h'.2⟩
theorem presentation_support_restriction {z' : Mri_100 L} (hz : Mri_100.compatible_ring_filtrations z z') (hx : Mri_100.weighted_witt_matrix_condition z z' x) (hy : Mri_100.weighted_witt_matrix_condition z z' y)
    (h : SquareCornerBounds (x ⊞₂ z) (y ⊞₂ z) c) : SquareCornerBounds x y c := by
  have sum := h.box (exists_root_reflection_matrix z' le_rfl)
  rwa [hz.double_translate_eq_self hx, hz.double_translate_eq_self hy, add_zero] at sum
end SquareCornerBounds

def con_103 (p : ℕ) {ι : Type} (x y : ℕ → ι → Mri_100 L) : Prop :=
  ∃ c : ℝ, ∀ᶠ D in atTop, ∀ i, SquareCornerBounds (x D i) (y D i) (c / (p : ℝ) ^ D)

namespace con_103
variable {p : ℕ} {ι ι' : Type} {x y z x' y' : ℕ → ι → Mri_100 L}
theorem exists_root_reflection_matrix (x : ℕ → ι → Mri_100 L) : con_103 p x x :=
  ⟨0, .of_forall fun D i => SquareCornerBounds.exists_root_reflection_matrix (x D i) (zero_div _).ge⟩
theorem ideal_morphism_transport (h : ∀ D i, x D i = y D i) : con_103 p x y := by
  obtain rfl : x = y := funext₂ h
  exact exists_root_reflection_matrix x
theorem symm (h : con_103 p x y) : con_103 p y x := h.imp fun _ hc => hc.mono fun _ hD i => (hD i).symm
theorem trans (h : con_103 p x y) (h' : con_103 p y z) : con_103 p x z := by
  obtain ⟨c, hc⟩ := h
  obtain ⟨c', hc'⟩ := h'
  refine ⟨c + c', ?_⟩
  filter_upwards [hc, hc'] with D hD hD' i
  exact add_div c c' _ ▸ (hD i).trans (hD' i)
theorem smul (e : ℕ → ι → lattice_automorphism_subgroup L) (h : con_103 p x y) : con_103 p (fun D i => e D i • x D i) fun D i => e D i • y D i :=
  h.imp fun _ hc => hc.mono fun D hD i => (hD i).smul (e D i)
theorem box (h : con_103 p x y) (h' : con_103 p x' y') :
    con_103 p (fun D i => x D i ⊞₂ x' D i) fun D i => y D i ⊞₂ y' D i := by
  obtain ⟨c, hc⟩ := h
  obtain ⟨c', hc'⟩ := h'
  refine ⟨c + c', ?_⟩
  filter_upwards [hc, hc'] with D hD hD' i
  exact add_div c c' _ ▸ (hD i).box (hD' i)
theorem comp (h : con_103 p x y) (f : ℕ → ι' → ι) : con_103 p (fun D i => x D (f D i)) fun D i => y D (f D i) :=
  h.imp fun _ hc => hc.mono fun D hD i => hD (f D i)
theorem comparison_of_reindex_on_support {J : Type} [Finite J] (f : ι → J)
    (h : ∀ j, con_103 p (fun D (i : {i // f i = j}) => x D i) fun D i => y D i) : con_103 p x y := by
  choose c hc using h
  obtain ⟨C, hC⟩ := (Set.finite_range c).bddAbove
  refine ⟨C, (eventually_all.2 hc).mono fun D hD i => (hD (f i) ⟨i, rfl⟩).mono ?_⟩
  exact div_le_div_of_nonneg_right (hC (Set.mem_range_self _)) (by positivity)
theorem presentation_support_restriction {z z' : Mri_100 L} (hz : Mri_100.compatible_ring_filtrations z z') (hx : ∀ D i, Mri_100.weighted_witt_matrix_condition z z' (x D i))
    (hy : ∀ D i, Mri_100.weighted_witt_matrix_condition z z' (y D i)) (h : con_103 p (fun D i => x D i ⊞₂ z) fun D i => y D i ⊞₂ z) : con_103 p x y :=
  h.imp fun _ hc => hc.mono fun D hD i => (hD i).presentation_support_restriction hz (hx D i) (hy D i)
end con_103
end Lattice

variable {K : Type} [Field K] {M M' : Fin_101.{0} K}

abbrev Moc_101 (M : Fin_101.{0} K) := M.toint_102.admissible_endomorphisms

def MatrixNormScaling (φ : Moc_101 M) (x y : M.F) (c : ℝ) : Prop := ∀ a, (x.step a).transform_submodule φ ≤ y.step (a - c)

def unit_action_hom : (Moc_101 M)ˣ →* lattice_automorphism_subgroup (M.Sub Unit) where
  toFun u := ⟨{ toFun := int_102.Sub.transform_submodule u.1, invFun := int_102.Sub.transform_submodule u⁻¹.1
                left_inv := int_102.Sub.transform_inverse_cancel u, right_inv := int_102.Sub.transform_inv_then_transform u
                map_rel_iff' := fun {a b} => ⟨fun h => (int_102.Sub.transform_inverse_cancel u a).ge.trans
                  ((int_102.Sub.transform_submodule_mono u⁻¹.1 h).trans (int_102.Sub.transform_inverse_cancel u b).le), int_102.Sub.transform_submodule_mono _⟩ },
    eventually_bounded_unit_ratio u⟩
  map_one' := Subtype.ext (OrderIso.ext (funext int_102.Sub.transform_submodule_one))
  map_mul' u v := Subtype.ext (OrderIso.ext (funext (int_102.Sub.transform_submodule_mul u.1 v.1)))
theorem scalar_action_transforms_filtration_steps (u : (Moc_101 M)ˣ) (x : M.F) (a : ℝ) : (unit_action_hom u • x).step a = (x.step a).transform_submodule u.1 := rfl

section AdmissibleSubobjectAction
variable {G : Type} [Group G] (b : Fin_101.AdmissibleSubobjectAction G M)
theorem inverse_action_cancel (g : G) (S : M.Sub Unit) : (b.hom g⁻¹).app Unit ((b.hom g).app Unit S) = S := by
  rw [← b.mul, inv_mul_cancel, b.one]
def lattice_action_hom : G →* lattice_automorphism_subgroup (M.Sub Unit) where
  toFun g := ⟨{ toFun := (b.hom g).app Unit, invFun := (b.hom g⁻¹).app Unit
                left_inv := inverse_action_cancel b g, right_inv := fun S => by rw [← b.mul, mul_inv_cancel, b.one]
                map_rel_iff' := (b.action_measure_preserving g).valuation_le_iff_inv_mul_mem_comap }, b.eta_100 g Unit⟩
  map_one' := Subtype.ext (OrderIso.ext (funext (b.one Unit)))
  map_mul' g h := Subtype.ext (OrderIso.ext (funext (b.mul g h Unit)))
end AdmissibleSubobjectAction

def loc_106 (Φ : M.toint_102.Hom M'.toint_102) : Moc_101 M →ₐ[K] Moc_101 M' := Φ.exists_compatible_endomorphism_map.choose
theorem transform_submodule_naturality (Φ : M.toint_102.Hom M'.toint_102) (φ : Moc_101 M) (S : M.Sub Unit) :
    Φ.app Unit (S.transform_submodule φ) = (Φ.app Unit S).transform_submodule (loc_106 Φ φ) := Φ.exists_compatible_endomorphism_map.choose_spec.2.1 φ Unit S
abbrev induced_element_map {Φ : M.toint_102.Hom M'.toint_102} (h : Fin_101.is_measure_preserving Φ) (x : M.F) : M'.F := Fin_101.map_mem_cone_of_maps_generators Φ (h Unit) x
theorem induced_element_step {Φ : M.toint_102.Hom M'.toint_102} (h : Fin_101.is_measure_preserving Φ) (x : M.F) (a : ℝ) :
    (induced_element_map h x).step a = Φ.app Unit (x.step a) := rfl
theorem induced_map_units_smul {Φ : M.toint_102.Hom M'.toint_102} (h : Fin_101.is_measure_preserving Φ) (u : (Moc_101 M)ˣ) (x : M.F) :
    induced_element_map h (unit_action_hom u • x) = unit_action_hom (Units.map (loc_106 Φ).toMonoidHom u) • induced_element_map h x :=
  Mri_100.ext (funext fun a => transform_submodule_naturality Φ u.1 (x.step a))
theorem square_corner_bounds_map_iff {Φ : M.toint_102.Hom M'.toint_102} (h : Fin_101.is_measure_preserving Φ) {x y : M.F} {c : ℝ} :
    SquareCornerBounds (induced_element_map h x) (induced_element_map h y) c ↔ SquareCornerBounds x y c :=
  and_congr (forall_congr' fun _ => h.valuation_le_iff_inv_mul_mem_comap) (forall_congr' fun _ => h.valuation_le_iff_inv_mul_mem_comap)
theorem matrix_norm_scaling_induced_iff {Φ : M.toint_102.Hom M'.toint_102} (h : Fin_101.is_measure_preserving Φ) {φ : Moc_101 M} {x y : M.F} {c : ℝ} :
    MatrixNormScaling (loc_106 Φ φ) (induced_element_map h x) (induced_element_map h y) c ↔ MatrixNormScaling φ x y c :=
  forall_congr' fun a => by rw [induced_element_step, induced_element_step, ← transform_submodule_naturality, h.valuation_le_iff_inv_mul_mem_comap]
theorem transport_mul_unit_action {G : Type} [Group G] (b : Fin_101.AdmissibleSubobjectAction G M) (g : G) (u : (Moc_101 M)ˣ) :
    lattice_action_hom b g * unit_action_hom u = unit_action_hom (Units.map (loc_106 (b.hom g)).toMonoidHom u) * lattice_action_hom b g :=
  Subtype.ext (OrderIso.ext (funext (transform_submodule_naturality (b.hom g) u.1)))

namespace MatrixNormScaling
variable {φ ψ : Moc_101 M} {x y z x' y' : M.F} {c c' : ℝ}
theorem mono (h : MatrixNormScaling φ x y c) (hc : c ≤ c') : MatrixNormScaling φ x y c' := fun a => (h a).trans (y.anti (sub_le_sub_left hc a))
theorem matrix_norm_scaling_refl (h : ∀ a, Stab φ (x.step a)) : MatrixNormScaling φ x x 0 := fun a => by
  rw [sub_zero]
  exact h a
theorem mul (h : MatrixNormScaling φ y z c) (h' : MatrixNormScaling ψ x y c') : MatrixNormScaling (φ * ψ) x z (c + c') := fun a => by
  rw [int_102.Sub.transform_submodule_mul, add_comm, ← sub_sub]
  exact (int_102.Sub.transform_submodule_mono φ (h' a)).trans (h _)
theorem exists_bounded_local_ideal_expansion : MatrixNormScaling 0 x y c := fun _ => (int_102.Sub.transform_zero _).trans_le bot_le
theorem add (h : MatrixNormScaling φ x y c) (h' : MatrixNormScaling ψ x y c) : MatrixNormScaling (φ + ψ) x y c :=
  fun a => (int_102.Sub.transform_add_le_sup φ ψ _).trans (sup_le (h a) (h' a))
theorem smul (a : K) (h : MatrixNormScaling φ x y c) : MatrixNormScaling (a • φ) x y c :=
  fun t => (int_102.Sub.transform_smul_le a φ _).trans (h t)
theorem box (h : MatrixNormScaling φ x y c) (h' : MatrixNormScaling φ x' y' c') : MatrixNormScaling φ (x ⊞₂ x') (y ⊞₂ y') (c + c') :=
  map_filtration_sum_le (L := M.Sub Unit) (fun _ _ => int_102.Sub.transform_submodule_mono φ) (Fin_101.transform_i_sup φ) h h'
theorem matrix_norm_scaling_left (h : MatrixNormScaling φ y z c) (h' : SquareCornerBounds x y c') : MatrixNormScaling φ x z (c + c') := fun a => by
  rw [add_comm, ← sub_sub]
  exact (int_102.Sub.transform_submodule_mono φ (h'.1 a)).trans (h _)
theorem matrix_norm_scaling_right (h : MatrixNormScaling φ x y c) (h' : SquareCornerBounds y z c') : MatrixNormScaling φ x z (c + c') := fun a => by
  rw [← sub_sub]
  exact (h a).trans (h'.1 _)
theorem valuation_left_eq_one_of_mul_1 (u : (Moc_101 M)ˣ) : MatrixNormScaling φ (unit_action_hom u • x) y c ↔ MatrixNormScaling (φ * u.1) x y c :=
  forall_congr' fun a => by rw [scalar_action_transforms_filtration_steps, int_102.Sub.transform_submodule_mul]
theorem norm_scaling_unit_action_iff (u : (Moc_101 M)ˣ) : MatrixNormScaling φ x (unit_action_hom u • y) c ↔ MatrixNormScaling (u⁻¹.1 * φ) x y c :=
  forall_congr' fun a => by
    rw [int_102.Sub.transform_submodule_mul]
    exact (unit_action_hom u).1.symm_apply_le.symm
theorem conj (h : MatrixNormScaling φ x y c) {u : (Moc_101 M)ˣ} (hu : Commute φ u.1) :
    MatrixNormScaling φ (unit_action_hom u • x) (unit_action_hom u • y) c := by
  rwa [valuation_left_eq_one_of_mul_1, norm_scaling_unit_action_iff, hu.eq, Units.inv_mul_cancel_left]
theorem presentation_support_restriction {z' : M.F} (hz : Mri_100.compatible_ring_filtrations z z') (hx : Mri_100.weighted_witt_matrix_condition z z' x) (hy : Mri_100.weighted_witt_matrix_condition z z' y)
    (hφ : ∀ a, Stab φ (z'.step a)) (h : MatrixNormScaling φ (x ⊞₂ z) (y ⊞₂ z) c) : MatrixNormScaling φ x y c := by
  have sum := h.box (matrix_norm_scaling_refl hφ)
  rwa [hz.double_translate_eq_self hx, hz.double_translate_eq_self hy, add_zero] at sum
end MatrixNormScaling
theorem square_bounds_iff_scaling {u : (Moc_101 M)ˣ} {x y : M.F} {c : ℝ} :
    SquareCornerBounds (unit_action_hom u • x) y c ↔ MatrixNormScaling u.1 x y c ∧ MatrixNormScaling u⁻¹.1 y x c :=
  and_congr Iff.rfl (forall_congr' fun _ => (unit_action_hom u).1.symm_apply_le.symm)

end Ari_102.Pri_101
