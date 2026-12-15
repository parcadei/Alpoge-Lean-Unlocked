module
public import P.PolynomialConditionOfDivisorSpaces_M11396

@[expose] public section

noncomputable section

namespace w_arith.AbelianHeights_1.PolynomialAlgebra_1

open w_arith.number_field_valuation_condition_1 TensorProduct valuation_level_condition

private theorem map_mem_of_mem_adjoin {A S A' S' : Type} [CommRing A] [CommRing S] [Algebra A S]
    [CommRing A'] [CommRing S'] [Algebra A' S'] (f : S →+* S') {s : Set S}
    {t : Subalgebra A' S'} (hA : ∀ a, f (algebraMap A S a) ∈ t) (hs : ∀ x ∈ s, f x ∈ t) {x : S}
    (hx : x ∈ Algebra.adjoin A s) : f x ∈ t := by
  induction hx using Algebra.adjoin_induction with
  | mem x hx => exact hs x hx
  | algebraMap a => exact hA a
  | add x y _ _ hx hy => rw [map_add]; exact add_mem hx hy
  | mul x y _ _ hx hy => rw [map_mul]; exact mul_mem hx hy

section Inclusion

variable {B B' K ι : Type} [CommRing B] [CommRing B'] [Field K] [Algebra B K] [Algebra B' K]
  {β : B →+* B'}

private theorem mem_adjoin_of_compatible_algebra_maps (hβ : ∀ b, algebraMap B' K (β b) = algebraMap B K b)
    (s : Set K) {x : K} (hx : x ∈ Algebra.adjoin B s) : x ∈ Algebra.adjoin B' s :=
  map_mem_of_mem_adjoin (RingHom.id K) (fun b => hβ b ▸ algebraMap_mem _ (β b))
    (fun _ h => Algebra.subset_adjoin h) hx

private def witt_base_change (y : ι → K) (hβ : ∀ b, algebraMap B' K (β b) = algebraMap B K b) :
    witt_transform_of_linear_independent B y →+* witt_transform_of_linear_independent B' y :=
  RingHom.codRestrict (witt_transform_of_linear_independent B y).val.toRingHom (witt_transform_of_linear_independent B' y) fun v => mem_adjoin_of_compatible_algebra_maps hβ _ v.2

private theorem witt_base_change_algebra_map (y : ι → K)
    (hβ : ∀ b, algebraMap B' K (β b) = algebraMap B K b) (b : B) :
    witt_base_change y hβ (algebraMap B (witt_transform_of_linear_independent B y) b) = algebraMap B' (witt_transform_of_linear_independent B' y) (β b) :=
  Subtype.ext (hβ b).symm

end Inclusion

variable {R K : Type} [CommRing R] [Field K] [Algebra R K] {g : ℕ} {F : ProjectiveChartData R K g}
  {B T : Type} [CommRing B] [Algebra R B] [Algebra B K] [CommRing T] [Algebra B T]

omit [Algebra R B] in
private theorem field_derivation_tmul {𝒟 : approximate_root_translation_type F B T} (h_loc_10644 : ∀ v, 𝒟.red v = (1 : T) ⊗ₜ[B] v)
    (a : Fin g) (t : T) (v : witt_transform_of_linear_independent B F.coord) : 𝒟.field a (t ⊗ₜ v) = t ⊗ₜ 𝒟.coordinate_derivations_1 a v := by
  have h := 𝒟.action_red a v
  rw [h_loc_10644, h_loc_10644] at h
  rw [← mul_one t, ← smul_eq_mul, ← smul_tmul', Derivation.map_smul, h, smul_tmul', smul_eq_mul]

private theorem coordinate_norm_is_unit (π : CompatibleCoordinateModel F B) (i : Fin g) : IsUnit (π.weighted_norm_mul_le i) := by
  unfold CompatibleCoordinateModel.weighted_norm_mul_le coordinate_factor_2
  split_ifs
  exacts [isUnit_one, π.polynomial_compatibility_7]

private theorem generating_point_base_change {B' : Type} [CommRing B'] [Algebra R B'] [Algebra B' K] (π : CompatibleCoordinateModel F B)
    (π' : CompatibleCoordinateModel F B') (E : Fin g → F.rank_condition_eq) (i : Fin g) (f : K) :
    π'.polynomial_eq_1.field E i f = π.polynomial_eq_1.field E i f := by
  simp_rw [GeneratingPointData.derivative_eq_det_update_row, π.residue_value_eq, π'.residue_value_eq, π.eq_trans_2, π'.eq_trans_2,
    π.deriv_eq, π'.deriv_eq]

theorem exists_compatible_root_translation_morphism : polynomial_degree_hypothesis_9 := by
  intro hI hL hC R K _ _ _ g F B T _ _ _ _ _ π B' T' _ _ _ _ _ π' 𝒟 h_arg_11444 β j hβ hj hs hs'
  obtain ⟨-, h_loc_10644, hlc, hch, h_loc_23654, -, h_loc_7392⟩ := hs
  obtain ⟨-, h_loc_13533, h_ne_zero_1132, h_loc_9530, h_loc_23643, -, h_arg_12876⟩ := hs'
  set incl := witt_base_change F.coord (β := (β : B →+* B')) hβ
  obtain ⟨ψ, hψ⟩ := hL B T (witt_transform_of_linear_independent B F.coord) (T' ⊗[B'] witt_transform_of_linear_independent B' F.coord)
    ((algebraMap T' _).comp j) (Algebra.TensorProduct.includeRight.toRingHom.comp incl)
    fun b => by
      simp only [RingHom.comp_apply, hj, AlgHom.toRingHom_eq_coe, RingHom.coe_coe,
        Algebra.TensorProduct.includeRight_apply, incl,
        Algebra.TensorProduct.algebraMap_apply, Algebra.algebraMap_self, RingHom.id_apply]
      rw [Algebra.algebraMap_eq_smul_one (A := T'), smul_tmul, ← Algebra.algebraMap_eq_smul_one]
      exact congrArg _ (witt_base_change_algebra_map F.coord hβ b).symm
  have hψ' : ∀ t v, ψ (t ⊗ₜ v) = j t ⊗ₜ incl v := fun t v => by
    rw [hψ]
    simp [Algebra.TensorProduct.algebraMap_apply]
  have h_loc_18213 : ∀ a, Units.map ψ.toMonoidHom (tensor_coordinate_unit F B T a) = tensor_coordinate_unit F B' T' a :=
    fun a => Units.ext <| (hψ' 1 _).trans (by rw [map_one]; rfl)
  have halg : ∀ r, ψ (algebraMap T _ r) = algebraMap T' _ (j r) := fun r => by
    simpa [Algebra.TensorProduct.algebraMap_apply] using hψ' r 1
  have hU : ∀ b, IsUnit (π'.weighted_norm_mul_le b * (β : B →+* B') (π.polynomial_eq_1.minor π.base)) :=
    fun b => (coordinate_norm_is_unit π' b).mul (π.polynomial_compatibility_7.map _)
  obtain ⟨m, hm⟩ : ∃ m : Fin g → Fin g → B', ∀ b i, m b i =
      Ring.inverse (π'.weighted_norm_mul_le b * (β : B →+* B') (π.polynomial_eq_1.minor π.base)) *
        (β : B →+* B') (π.exists_nonzero_coeff_expansion π'.base b i) := ⟨_, fun _ _ => rfl⟩
  have h_loc_16179 : ∀ b a, algebraMap B' K (π'.weighted_norm_mul_le b * (β : B →+* B') (π.polynomial_eq_1.minor π.base)) *
      algebraMap B' K (m b a) = algebraMap B K (π.exists_nonzero_coeff_expansion π'.base b a) := fun b a => by
    rw [← map_mul, hm, ← mul_assoc, Ring.mul_inverse_cancel _ (hU b), one_mul,
      AlgHom.coe_toRingHom, hβ]
  have hlo_102 : ∀ b v, h_arg_11444.coordinate_derivations_1 b (incl v) = ∑ a, m b a • incl (𝒟.coordinate_derivations_1 a v) := by
    intro b v
    apply Subtype.ext
    apply mul_left_cancel₀ ((hU b).map (algebraMap B' K)).ne_zero
    have hsum : algebraMap B' K (π'.weighted_norm_mul_le b * (β : B →+* B') (π.polynomial_eq_1.minor π.base)) *
        ((∑ a, m b a • incl (𝒟.coordinate_derivations_1 a v) : witt_transform_of_linear_independent B' F.coord) : K) =
          ∑ a, algebraMap B K (π.polynomial_eq_1.minor (Function.update π'.base b (π.base a))) *
            π.polynomial_eq_1.field π.base a v := by
      rw [AddSubmonoidClass.coe_finsetSum, Finset.mul_sum]
      refine Finset.sum_congr rfl fun a _ => ?_
      rw [Subalgebra.coe_smul, Algebra.smul_def, ← mul_assoc, h_loc_16179, CompatibleCoordinateModel.exists_nonzero_coeff_expansion, map_mul,
        mul_assoc, ← h_loc_7392 a v]
      rfl
    rw [hsum, ← (hI B K _ _ g F.coord π.polynomial_eq_1 π.injective).1 π.base π'.base b v, map_mul,
      mul_comm (algebraMap B' K _), mul_assoc, h_arg_12876, AlgHom.coe_toRingHom, hβ, generating_point_base_change π π']
    rfl
  refine ⟨{
      map_additive_coeffs := j
      onFun := ψ
      matrix := fun b i => algebraMap B' T' (m b i)
      on_fun_algebra_map := halg
      maps_to_parameter_fiber := fun c z hz => ?_
      map_pole := fun c => ?_
      field_on_fun := fun b z => ?_
      onBase := β
      ring_hom := incl
      map_algebra_map := witt_base_change_algebra_map F.coord hβ
      reduction_commutes := fun v => by rw [h_loc_10644, h_loc_13533, hψ', map_one]
      map_mem_of_mem := fun c v wed_100 => ?_ }, rfl, rfl, fun _ => rfl, hψ', fun b i => ?_⟩
  · rw [hch] at hz
    rw [h_loc_9530]
    refine map_mem_of_mem_adjoin ψ (fun r => halg r ▸ algebraMap_mem _ _) ?_ hz
    rintro _ ⟨a, rfl⟩
    refine Algebra.subset_adjoin ⟨a, ?_⟩
    beta_reduce
    rw [← h_loc_18213 a, ← h_loc_18213 c, ← map_inv, ← map_mul]
    rfl
  · rw [h_loc_23654, h_loc_23643, ← h_loc_18213 c, ← map_inv]
    rfl
  · induction z with
    | tmul t v =>
      rw [hψ', field_derivation_tmul h_loc_13533, hlo_102, tmul_sum]
      refine Finset.sum_congr rfl fun a _ => ?_
      rw [field_derivation_tmul h_loc_10644, hψ', smul_tmul', smul_eq_mul, ← Algebra.smul_def, smul_tmul]
    | add x y hx hy => simp only [map_add, hx, hy, smul_add, Finset.sum_add_distrib]
  · rw [hlc] at wed_100
    rw [h_ne_zero_1132]
    exact ((hC B' K _ F.coord F.selected_coordinate_ne_zero_of_minor_ne_zero F.origin).1 c _).2
      (mem_adjoin_of_compatible_algebra_maps hβ _ (((hC B K _ F.coord F.selected_coordinate_ne_zero_of_minor_ne_zero F.origin).1 c v).1 wed_100))
  · dsimp only
    rw [← map_mul, hm, ← mul_assoc, Ring.mul_inverse_cancel _ (hU b), one_mul]

end w_arith.AbelianHeights_1.PolynomialAlgebra_1
