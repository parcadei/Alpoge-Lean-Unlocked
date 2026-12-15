module
public import P.ChartCoordinateNeZero_M63183
public import P.BoundedDegreeRepresentation_M12240
public import P.DerivationConstraintOfEtale_M20424
import P.ExistsAnalyticInverseAdd_M16151

@[expose] public section

noncomputable section
namespace Corollaries_1.GeneratedCotangent_1
open NumberField Height Module MvPolynomial

namespace EffectiveForm_1
open w_arith.V.EffectiveForm_1 IntermediateFieldPolynomials

variable {r : ℕ} {B : Finset (Fin (r + 1))}

section Integral

variable {G : ℕ → ℕ} {k : Type} [Field k] [NumberField k] {θ : k} {ι : Type}
  {ρ : ι → MvPolynomial (Fin (r + 1)) k} {μ : MvPolynomial Unit ℤ}
  {qs : MvPolynomial (Option (Fin (r + 1))) ℤ} {e : ℕ} {F : Type} [Field F] [Algebra k F]
  {z : Fin (r + 1) → F} {o : Fin (r + 1)} {m₀ : ℕ} (intermediate_field_matrix_condition_8 : PolynomialSpecializationData G θ ρ μ qs e z o B m₀)

private theorem invariant_siegel_family_bound {G : ℕ → ℕ} (hint : Pol_100.Integral G) (E : FinitelyIndexedField)
    (g : ℕ) {γ κ : Type} [Fintype γ] [Fintype κ] (c : γ → E.K) (a : κ → E.K) (hc : E.Inv_100 g c)
    (ha : E.Inv_100 g a) (hcard : Fintype.card κ + 1 ≤ g) {n' g' : ℕ} (hn' : 0 < n')
    (D : Basis (Fin n') E.K (Derivation ℚ E.K E.K))
    (hK : ∀ x : E.K, ∃ p ∈ Algebra.adjoin (gen c) (Set.range a),
      ∃ q ∈ Algebra.adjoin (gen c) (Set.range a), x = p / q)
    (w : Fin g' → Fin n' → E.K) (s f : E.K)
    (hw : ∀ j, w j ∈ Submodule.span (Algebra.adjoin (gen c) (Set.range a))
      {y | ∃ u ∈ Algebra.adjoin (gen c) (Set.range a), y = fun i => D i u})
    (hs : s ∈ Algebra.adjoin (gen c) (Set.range a)) (hs0 : s ≠ 0) (eq_zero_of_rat_mul_integral : f ≠ 0)
    (dif_105 : ∀ I : Fin n' → Fin g',
      (Matrix.of fun i => w (I i)).det / f ∈ Algebra.adjoin (gen c) (Set.range a))
    (h_loc_6512 : ∀ (J : Fin n' → Fin g') (i₀ : Fin n'),
      (Matrix.updateRow (Matrix.of fun i => w (J i)) i₀ fun i => D i s / s).det / f ∈
        Algebra.adjoin (gen c) (Set.range a))
    (log_height_le_of_size_bound : Alg_102 g E.y s⁻¹)
    (hyz : ∀ I : Fin n' → Fin g', Alg_102 g E.y ((Matrix.of fun i => w (I i)).det / f)⁻¹)
    (I₀ : Fin n' → Fin g') :
    ∃ N : ℕ, N ≤ G g ∧ ∀ I : Fin n' → Fin g',
      IsIntegral (Algebra.adjoin (gen c) (Set.range a))
        (((Matrix.of fun i => w (I i)).det / f) ^ N / s) := by
  obtain ⟨n, rfl⟩ : ∃ n, n' = n + 1 := ⟨n' - 1, by omega⟩
  refine (siegel_family_basis_bound hint E g c a hc ha hcard D hK w s f hw hs hs0 eq_zero_of_rat_mul_integral dif_105
    (fun J => ?_) log_height_le_of_size_bound hyz).imp fun N h => ⟨h.2.1, h.2.2⟩
  convert h_loc_6512 (Fin.cons (I₀ 0) J) 0 using 3
  ext i j
  refine Fin.cases ?_ (fun i => ?_) i <;> simp [Matrix.updateRow_apply, Fin.succ_ne_zero]

def PolynomialSpecializationData.extension_complexity_bound : Unit → intermediate_field_matrix_condition_8.Z.K := fun _ => intermediate_field_matrix_condition_8.w marked_index_space.exists_aeval_compatible_specialization

open Classical in
def PolynomialSpecializationData.specialized_coordinate_value (ω : HomogeneousMatrixFamily ρ) (b : B) (f₀ : intermediate_field_matrix_condition_8.Z.K) :
    Fin (r + 1) ⊕ (intermediate_field_matrix_condition_8.Z.coordinate_value_finset (extension_coordinates intermediate_field_matrix_condition_8.Z ω) (aeval intermediate_field_matrix_condition_8.Z.ξ (specialise_1 θ qs)) e b) →
      intermediate_field_matrix_condition_8.Z.K :=
  Sum.elim (fun l => intermediate_field_matrix_condition_8.w (marked_index_space.exists_factor_cyclic_quotient l b)) fun f => f / f₀

theorem PolynomialSpecializationData.algebra_map_mem_gen (hθ : IntermediateField.adjoin ℚ {θ} = ⊤) (c : k) :
    algebraMap k intermediate_field_matrix_condition_8.Z.K c ∈ gen intermediate_field_matrix_condition_8.extension_complexity_bound := by
  have h : c ∈ IntermediateField.adjoin ℚ {θ} := hθ ▸ IntermediateField.mem_top
  have h2 : (algebraMap k intermediate_field_matrix_condition_8.Z.K).toRatAlgHom c ∈
      (IntermediateField.adjoin ℚ {θ}).map (algebraMap k intermediate_field_matrix_condition_8.Z.K).toRatAlgHom :=
    ⟨c, h, rfl⟩
  rw [IntermediateField.adjoin_map, Set.image_singleton] at h2
  have hr : Set.range intermediate_field_matrix_condition_8.extension_complexity_bound = {algebraMap k intermediate_field_matrix_condition_8.Z.K θ} := by
    ext
    simp [PolynomialSpecializationData.extension_complexity_bound, intermediate_field_matrix_condition_8.specialization_eq_algebra_map, eq_comm]
  rw [gen, hr]
  simpa using h2

theorem PolynomialSpecializationData.exists_scalar_preimage {a : intermediate_field_matrix_condition_8.Z.K} (ha : a ∈ gen intermediate_field_matrix_condition_8.extension_complexity_bound) :
    ∃ c : k, algebraMap k intermediate_field_matrix_condition_8.Z.K c = a := by
  have hle : gen intermediate_field_matrix_condition_8.extension_complexity_bound ≤ (algebraMap k intermediate_field_matrix_condition_8.Z.K).toRatAlgHom.fieldRange := by
    rw [gen, IntermediateField.adjoin_le_iff]
    rintro _ ⟨u, rfl⟩
    exact ⟨θ, by simp [PolynomialSpecializationData.extension_complexity_bound, intermediate_field_matrix_condition_8.specialization_eq_algebra_map]⟩
  exact hle ha

theorem PolynomialSpecializationData.indicator_transform_mono (hθ : IntermediateField.adjoin ℚ {θ} = ⊤) (ω : HomogeneousMatrixFamily ρ) (b : B)
    (f₀ : intermediate_field_matrix_condition_8.Z.K) {x : intermediate_field_matrix_condition_8.Z.K} (hx : x ∈ intermediate_field_matrix_condition_8.Z.exists_chart_for_parameter_fiber b) :
    x ∈ Algebra.adjoin (gen intermediate_field_matrix_condition_8.extension_complexity_bound) (Set.range (intermediate_field_matrix_condition_8.specialized_coordinate_value ω b f₀)) := by
  induction hx using Algebra.adjoin_induction with
  | mem x hx =>
    obtain ⟨l, rfl⟩ := hx
    have h : intermediate_field_matrix_condition_8.w (marked_index_space.exists_factor_cyclic_quotient l b) = intermediate_field_matrix_condition_8.Z.ξ l / intermediate_field_matrix_condition_8.Z.ξ b := by
      rw [eq_div_iff (intermediate_field_matrix_condition_8.coordinate_ne_zero_3 b), intermediate_field_matrix_condition_8.coordinate_ratio_mul]
    exact Algebra.subset_adjoin ⟨Sum.inl l, by simp [PolynomialSpecializationData.specialized_coordinate_value, h]⟩
  | algebraMap c =>
    exact Subalgebra.algebraMap_mem _ (⟨_, intermediate_field_matrix_condition_8.algebra_map_mem_gen hθ c⟩ : gen intermediate_field_matrix_condition_8.extension_complexity_bound)
  | add x y _ _ hx hy => exact add_mem hx hy
  | mul x y _ _ hx hy => exact mul_mem hx hy

theorem PolynomialSpecializationData.mem_span_over_generated_algebra (hθ : IntermediateField.adjoin ℚ {θ} = ⊤) (ω : HomogeneousMatrixFamily ρ)
    (b : B) (f₀ : intermediate_field_matrix_condition_8.Z.K) {v : Fin intermediate_field_matrix_condition_8.Z.n → intermediate_field_matrix_condition_8.Z.K} (wed_100 : v ∈ intermediate_field_matrix_condition_8.Z.exists_lift_of_reduction b) :
    v ∈ Submodule.span (Algebra.adjoin (gen intermediate_field_matrix_condition_8.extension_complexity_bound) (Set.range (intermediate_field_matrix_condition_8.specialized_coordinate_value ω b f₀)))
      {y | ∃ u ∈ Algebra.adjoin (gen intermediate_field_matrix_condition_8.extension_complexity_bound) (Set.range (intermediate_field_matrix_condition_8.specialized_coordinate_value ω b f₀)),
        y = fun i => intermediate_field_matrix_condition_8.Z.D i u} := by
  induction wed_100 using Submodule.span_induction with
  | mem x hx =>
    obtain ⟨u, hu, rfl⟩ := hx
    exact Submodule.subset_span ⟨u, intermediate_field_matrix_condition_8.indicator_transform_mono hθ ω b f₀ hu, rfl⟩
  | zero => exact zero_mem _
  | add x y _ _ hx hy => exact add_mem hx hy
  | smul c x _ hx =>
    exact Submodule.smul_mem _ (⟨c, intermediate_field_matrix_condition_8.indicator_transform_mono hθ ω b f₀ c.2⟩ :
      Algebra.adjoin (gen intermediate_field_matrix_condition_8.extension_complexity_bound) (Set.range (intermediate_field_matrix_condition_8.specialized_coordinate_value ω b f₀))) hx

open Classical in
theorem PolynomialSpecializationData.card_marked_indices_le_iterate (hG : Num_100 G) (hr : r + 1 ≤ intermediate_field_matrix_condition_8.m) {ω : HomogeneousMatrixFamily ρ}
    (h_le_6218 : ω.g ≤ intermediate_field_matrix_condition_8.m) (t : intermediate_field_matrix_condition_8.Z.K) (b : Fin (r + 1)) :
    (intermediate_field_matrix_condition_8.Z.coordinate_value_finset (extension_coordinates intermediate_field_matrix_condition_8.Z ω) t e b).card ≤ G^[3] intermediate_field_matrix_condition_8.m := by
  have hn : intermediate_field_matrix_condition_8.Z.n ≤ intermediate_field_matrix_condition_8.m := (Nat.le_succ_of_le intermediate_field_matrix_condition_8.scale_error_le_fourth_pow).trans hr
  have h1 : ω.g ^ intermediate_field_matrix_condition_8.Z.n ≤ G^[1] intermediate_field_matrix_condition_8.m := hG.pow_le_span_bounded_monomials (i := 0) h_le_6218 hn
  have h2 : ω.g ^ intermediate_field_matrix_condition_8.Z.n * intermediate_field_matrix_condition_8.Z.n ≤ G^[2] intermediate_field_matrix_condition_8.m := hG.mat_101 h1 (hG.up (i := 0) hn (by norm_num))
  have h3 := hG.lev_100 (hG.up h1 (by norm_num : 1 ≤ 2)) h2
  refine (Finset.card_union_le _ _).trans (le_trans ?_ h3)
  refine Nat.add_le_add (Finset.card_image_le.trans ?_) (Finset.card_image_le.trans ?_) <;> simp

theorem PolynomialSpecializationData.intermediate_matrix_complexity_bound (hG : Num_100 G) (hr : r + 1 ≤ intermediate_field_matrix_condition_8.m) :
    intermediate_field_matrix_condition_8.reconstruction_field.Inv_100 (G^[5] intermediate_field_matrix_condition_8.m) intermediate_field_matrix_condition_8.extension_complexity_bound :=
  ⟨(Nat.le_succ_of_le intermediate_field_matrix_condition_8.card_parameter_set_le_cube).trans (hr.trans (hG.le_iterate_of_growth 5 _)),
    Fintype.card_unit.trans_le (le_trans (by omega) (hr.trans (hG.le_iterate_of_growth 5 _))),
    fun _ => Alg_102.mono (hG.iterate_le_size_add_mul (i := 1) (by norm_num) le_rfl) (intermediate_field_matrix_condition_8.size _)⟩

open Classical in
theorem PolynomialSpecializationData.bounded_specialization_criterion (hG : Num_100 G) (h_loc_23921 : Pol_100.EquivariantRadialContraction G) (hr : r + 1 ≤ intermediate_field_matrix_condition_8.m)
    {ω : HomogeneousMatrixFamily ρ} {g : ℕ} (hg : g ≤ G intermediate_field_matrix_condition_8.m) (h_le_6218 : ω.g ≤ intermediate_field_matrix_condition_8.m)
    (hc : ∀ a b l, ∃ q, Bounded_1 g q ∧ specialise_1 θ q = ω.c a b l)
    (hs : (specialise_1 θ qs).IsHomogeneous e) (log_height_le_of_size_bound : aeval z (specialise_1 θ qs) ≠ 0)
    (hB : ∀ b, b ∈ B ↔ z b ≠ 0) (b : B) {f₀ : intermediate_field_matrix_condition_8.Z.K}
    (hf₀ : f₀ ∈ intermediate_field_matrix_condition_8.Z.coordinate_value_finset (extension_coordinates intermediate_field_matrix_condition_8.Z ω) (aeval intermediate_field_matrix_condition_8.Z.ξ (specialise_1 θ qs)) e b)
    (eq_zero_of_rat_mul_integral : f₀ ≠ 0) :
    intermediate_field_matrix_condition_8.reconstruction_field.Inv_100 (G^[5] intermediate_field_matrix_condition_8.m) (intermediate_field_matrix_condition_8.specialized_coordinate_value ω b f₀) ∧
      Fintype.card (Fin (r + 1) ⊕
        (intermediate_field_matrix_condition_8.Z.coordinate_value_finset (extension_coordinates intermediate_field_matrix_condition_8.Z ω) (aeval intermediate_field_matrix_condition_8.Z.ξ (specialise_1 θ qs)) e b)) + 1 ≤
        G^[5] intermediate_field_matrix_condition_8.m := by
  have h_le_3817 : 1 ≤ G^[4] intermediate_field_matrix_condition_8.m := le_trans (by omega) (hr.trans (hG.le_iterate_of_growth 4 _))
  have hcard : Fintype.card (Fin (r + 1) ⊕
      (intermediate_field_matrix_condition_8.Z.coordinate_value_finset (extension_coordinates intermediate_field_matrix_condition_8.Z ω) (aeval intermediate_field_matrix_condition_8.Z.ξ (specialise_1 θ qs)) e b)) + 1 ≤
      G^[5] intermediate_field_matrix_condition_8.m := by
    rw [Fintype.card_sum, Fintype.card_fin, Fintype.card_coe]
    have h3 := intermediate_field_matrix_condition_8.card_marked_indices_le_iterate hG hr h_le_6218 (aeval intermediate_field_matrix_condition_8.Z.ξ (specialise_1 θ qs)) b
    have h4 : r + 1 + 1 ≤ G^[3] intermediate_field_matrix_condition_8.m :=
      (Nat.add_le_add_right hr 1).trans ((by omega : intermediate_field_matrix_condition_8.m + 1 ≤ intermediate_field_matrix_condition_8.m + 2).trans
        ((hG.add_two_le_majorant_1 _).trans (hG.iterate_le_size_add_mul (i := 1) (by norm_num) le_rfl)))
    have h5 := hG.lev_100 h4 h3
    exact (by omega : r + 1 + _ + 1 ≤ r + 1 + 1 + _).trans
      (h5.trans (hG.iterate_le_size_add_mul (by norm_num) le_rfl))
  refine ⟨⟨(Nat.le_succ_of_le intermediate_field_matrix_condition_8.card_parameter_set_le_cube).trans (hr.trans (hG.le_iterate_of_growth 5 _)),
    (Nat.le_succ _).trans hcard, ?_⟩, hcard⟩
  rintro (l | ⟨f, hf⟩)
  · exact Alg_102.mono (hG.iterate_le_size_add_mul (i := 1) (by norm_num) le_rfl) (intermediate_field_matrix_condition_8.size _)
  · exact bounded_quotient_algebraic_size h_loc_23921 _ h_le_3817 (intermediate_field_matrix_condition_8.homogeneous_specialization_bound_1 hG h_loc_23921 hr hg hc hs log_height_le_of_size_bound hB b hf)
      (intermediate_field_matrix_condition_8.homogeneous_specialization_bound_1 hG h_loc_23921 hr hg hc hs log_height_le_of_size_bound hB b hf₀) eq_zero_of_rat_mul_integral

open Classical in
theorem PolynomialSpecializationData.homogeneous_matrix_family_bound (hG : Num_100 G) (h_loc_23921 : Pol_100.EquivariantRadialContraction G) (hr : r + 1 ≤ intermediate_field_matrix_condition_8.m)
    (hθ : IntermediateField.adjoin ℚ {θ} = ⊤) {deg : ι → ℕ}
    (hρ : ∀ i, (ρ i).IsHomogeneous (deg i)) {ω : HomogeneousMatrixFamily ρ} {g : ℕ} (hg : g ≤ G intermediate_field_matrix_condition_8.m)
    (h_le_6218 : ω.g ≤ intermediate_field_matrix_condition_8.m) (hc : ∀ a b l, ∃ q, Bounded_1 g q ∧ specialise_1 θ q = ω.c a b l)
    (hs : (specialise_1 θ qs).IsHomogeneous e) (log_height_le_of_size_bound : aeval z (specialise_1 θ qs) ≠ 0)
    (hB : ∀ b, b ∈ B ↔ z b ≠ 0) (b : B) {f₀ : intermediate_field_matrix_condition_8.Z.K}
    (hf₀ : f₀ ∈ intermediate_field_matrix_condition_8.Z.coordinate_value_finset (extension_coordinates intermediate_field_matrix_condition_8.Z ω) (aeval intermediate_field_matrix_condition_8.Z.ξ (specialise_1 θ qs)) e b)
    (eq_zero_of_rat_mul_integral : f₀ ≠ 0) (I : Fin intermediate_field_matrix_condition_8.Z.n → Fin ω.g) :
    IsIntegral (Algebra.adjoin (gen intermediate_field_matrix_condition_8.extension_complexity_bound) (Set.range (intermediate_field_matrix_condition_8.specialized_coordinate_value ω b f₀)))
      ((intermediate_field_matrix_condition_8.Z.row_100 (extension_coordinates intermediate_field_matrix_condition_8.Z ω) I / f₀) ^ (G^[6] intermediate_field_matrix_condition_8.m) / intermediate_field_matrix_condition_8.w (marked_index_space.exists_etale_principal_quotient b)) := by
  set A := Algebra.adjoin (gen intermediate_field_matrix_condition_8.extension_complexity_bound) (Set.range (intermediate_field_matrix_condition_8.specialized_coordinate_value ω b f₀))
  set s := intermediate_field_matrix_condition_8.w (marked_index_space.exists_etale_principal_quotient b)
  set t := aeval intermediate_field_matrix_condition_8.Z.ξ (specialise_1 θ qs)
  have hs0 : s ≠ 0 := intermediate_field_matrix_condition_8.marked_weight_ne_zero hs log_height_le_of_size_bound hB b
  have hsub : ∀ f ∈ intermediate_field_matrix_condition_8.Z.coordinate_value_finset (extension_coordinates intermediate_field_matrix_condition_8.Z ω) t e b, f / f₀ ∈ A :=
    fun f hf => Algebra.subset_adjoin ⟨Sum.inr ⟨f, hf⟩, rfl⟩
  have h_loc_8800 : ∀ I, intermediate_field_matrix_condition_8.Z.row_100 (extension_coordinates intermediate_field_matrix_condition_8.Z ω) I ∈ intermediate_field_matrix_condition_8.Z.coordinate_value_finset (extension_coordinates intermediate_field_matrix_condition_8.Z ω) t e b :=
    fun I => Finset.mem_union_left _ (Finset.mem_image_of_mem _ (Finset.mem_univ I))
  suffices h : ∃ N ≤ G^[6] intermediate_field_matrix_condition_8.m, IsIntegral A ((intermediate_field_matrix_condition_8.Z.row_100 (extension_coordinates intermediate_field_matrix_condition_8.Z ω) I / f₀) ^ N / s) by
    obtain ⟨N, hN, hint⟩ := h
    rw [show G^[6] intermediate_field_matrix_condition_8.m = (G^[6] intermediate_field_matrix_condition_8.m - N) + N by omega, pow_add, mul_div_assoc]
    exact ((isIntegral_algebraMap (R := A) (x := ⟨_, hsub _ (h_loc_8800 I)⟩)).pow _).mul hint
  by_cases hn : intermediate_field_matrix_condition_8.Z.n = 0
  · exact ⟨0, Nat.zero_le _, (intermediate_field_matrix_condition_8.Z.is_algebraic_of_dimension_zero hn _).isIntegral.tower_top⟩
  have h_loc_9908 : intermediate_field_matrix_condition_8.m ≤ G^[5] intermediate_field_matrix_condition_8.m := hG.le_iterate_of_growth 5 _
  have h_le_3817 : 1 ≤ G^[4] intermediate_field_matrix_condition_8.m := le_trans (by omega) (hr.trans (hG.le_iterate_of_growth 4 _))
  have hsize := fun {f} (hf : f ∈ intermediate_field_matrix_condition_8.Z.coordinate_value_finset (extension_coordinates intermediate_field_matrix_condition_8.Z ω) t e b) =>
    intermediate_field_matrix_condition_8.homogeneous_specialization_bound_1 hG h_loc_23921 hr hg hc hs log_height_le_of_size_bound hB b hf
  obtain ⟨h_arg_8555, hcard⟩ := intermediate_field_matrix_condition_8.bounded_specialization_criterion hG h_loc_23921 hr hg h_le_6218 hc hs log_height_le_of_size_bound hB b hf₀ eq_zero_of_rat_mul_integral
  have h_loc_1366 := intermediate_field_matrix_condition_8.intermediate_matrix_complexity_bound hG hr
  have hK : ∀ x : intermediate_field_matrix_condition_8.Z.K, ∃ p ∈ A, ∃ q ∈ A, x = p / q := fun x => by
    obtain ⟨p, hp, q, hq, rfl⟩ := intermediate_field_matrix_condition_8.Z.exists_chart_fraction b (intermediate_field_matrix_condition_8.coordinate_ne_zero_3 b) x
    exact ⟨p, intermediate_field_matrix_condition_8.indicator_transform_mono hθ ω b f₀ hp, q, intermediate_field_matrix_condition_8.indicator_transform_mono hθ ω b f₀ hq, rfl⟩
  have hw : ∀ j, extension_coordinates intermediate_field_matrix_condition_8.Z ω j ∈ Submodule.span A {y | ∃ u ∈ A, y = fun i => intermediate_field_matrix_condition_8.Z.D i u} :=
    fun j => intermediate_field_matrix_condition_8.mem_span_over_generated_algebra hθ ω b f₀
      ((number_field_extension_condition_holds_14 k r ι ρ deg hρ ω intermediate_field_matrix_condition_8.Z intermediate_field_matrix_condition_8.eqns).1 j b (intermediate_field_matrix_condition_8.coordinate_ne_zero_3 b))
  have hsA : s ∈ A := by
    have h := intermediate_field_matrix_condition_8.Z.normalized_aeval_mem_chart _ hs b (intermediate_field_matrix_condition_8.coordinate_ne_zero_3 b)
    rw [← intermediate_field_matrix_condition_8.coordinate_pow_eq_specialization b, mul_div_cancel_right₀ _ (pow_ne_zero _ (intermediate_field_matrix_condition_8.coordinate_ne_zero_3 b))] at h
    exact intermediate_field_matrix_condition_8.indicator_transform_mono hθ ω b f₀ h.2
  have h_loc_6512 : ∀ (J : Fin intermediate_field_matrix_condition_8.Z.n → Fin ω.g) (i₀ : Fin intermediate_field_matrix_condition_8.Z.n),
      (Matrix.updateRow (Matrix.of fun i => extension_coordinates intermediate_field_matrix_condition_8.Z ω (J i)) i₀
        fun i => intermediate_field_matrix_condition_8.Z.D i s / s).det / f₀ ∈ A := by
    intro J i₀
    have hd : (fun i => intermediate_field_matrix_condition_8.Z.D i s / s) = intermediate_field_matrix_condition_8.Z.coordinate_power_vector t e b :=
      funext fun i => (intermediate_field_matrix_condition_8.marked_index_comparison b i).symm
    have hm : intermediate_field_matrix_condition_8.Z.matrix_coordinate_term (extension_coordinates intermediate_field_matrix_condition_8.Z ω) (intermediate_field_matrix_condition_8.Z.coordinate_power_vector t e b) J i₀ ∈
        intermediate_field_matrix_condition_8.Z.coordinate_value_finset (extension_coordinates intermediate_field_matrix_condition_8.Z ω) t e b :=
      Finset.mem_union_right _ (Finset.mem_image.mpr ⟨(J, i₀), Finset.mem_univ _, rfl⟩)
    rw [hd]
    exact hsub _ hm
  have h_loc_22036 : Alg_102 (G^[5] intermediate_field_matrix_condition_8.m) intermediate_field_matrix_condition_8.reconstruction_field.y s⁻¹ :=
    Alg_102.mono (hG.iterate_le_size_add_mul (i := 2) (j := 5) (by norm_num) le_rfl)
      (h_loc_23921.alg_size_arithmetic.exi_104 (intermediate_field_matrix_condition_8.size _))
  have hyz : ∀ I, Alg_102 (G^[5] intermediate_field_matrix_condition_8.m) intermediate_field_matrix_condition_8.reconstruction_field.y (intermediate_field_matrix_condition_8.Z.row_100 (extension_coordinates intermediate_field_matrix_condition_8.Z ω) I / f₀)⁻¹ := by
    intro I
    rw [inv_div]
    by_cases h0 : intermediate_field_matrix_condition_8.Z.row_100 (extension_coordinates intermediate_field_matrix_condition_8.Z ω) I = 0
    · rw [h0, div_zero]
      exact Alg_102.mono (le_trans (by omega : 2 ≤ intermediate_field_matrix_condition_8.m + 2) ((hG.add_two_le_majorant_1 _).trans
        (hG.iterate_le_size_add_mul (i := 1) (j := 5) (by norm_num) le_rfl)))
        (alg_of_size_of_zero_or_one _ (Or.inl rfl))
    · exact bounded_quotient_algebraic_size h_loc_23921 _ h_le_3817 (hsize hf₀) (hsize (h_loc_8800 I)) h0
  obtain ⟨N, hN, hint⟩ := invariant_siegel_family_bound h_loc_23921.finite_monomial_family_bound intermediate_field_matrix_condition_8.reconstruction_field
    (G^[5] intermediate_field_matrix_condition_8.m) intermediate_field_matrix_condition_8.extension_complexity_bound (intermediate_field_matrix_condition_8.specialized_coordinate_value ω b f₀) h_loc_1366 h_arg_8555 hcard (Nat.pos_of_ne_zero hn)
    intermediate_field_matrix_condition_8.Z.D hK (extension_coordinates intermediate_field_matrix_condition_8.Z ω) s f₀ hw hsA hs0 eq_zero_of_rat_mul_integral (fun I => hsub _ (h_loc_8800 I)) h_loc_6512 h_loc_22036
    hyz I
  exact ⟨N, hN, hint I⟩

end Integral

end EffectiveForm_1

end Corollaries_1.GeneratedCotangent_1
