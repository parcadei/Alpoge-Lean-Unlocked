module
public import P.ScaleErrorLeFourthPow_M37522
public import P.SpecializationBoundOfPolynomialRelatio_M27321
public import P.PrimePowerWindowBounds_M18251
public import P.Jump_M35996
import P.AevalSmulOfHomogeneous_M19194
import P.FgAdjoinAndIsTranscendenceBasis_M56140
import P.ResidueCongrMul_M43385
import P.ExistsAnalyticInverseAdd_M16151

@[expose] public section

noncomputable section
namespace Corollaries_1.GeneratedCotangent_1
open NumberField Height Module MvPolynomial

namespace EffectiveForm_1
open w_arith.V.EffectiveForm_1

variable {r : ℕ}

section Values
variable {K F : Type} [Field K] [Field F] (φ : w_arith.V.FieldValuedPoint K F)

private theorem rat_cast_mem_and_val [CharZero K] [CharZero F] (q : ℚ) (hq : (q : K) ∈ φ.A) :
    φ.val (q : K) = q := by
  have hd : ((q.den : ℤ) : K) ∈ φ.A := intCast_mem φ.A _
  have hnum : ((q.den : ℤ) : K) * (q : K) = (q.num : K) := by
    rw [Int.cast_natCast, Rat.cast_def, mul_div_cancel₀ _ (Nat.cast_ne_zero.mpr q.den_ne_zero)]
  have hmul : ((q.den : ℤ) : F) * φ.val (q : K) = q.num := by
    rw [← φ.val_int_cast (q.den : ℤ), ← φ.residue_congr_mul hd hq, hnum, φ.val_int_cast]
  have hden : ((q.den : ℤ) : F) ≠ 0 := by exact_mod_cast q.den_ne_zero
  apply mul_left_cancel₀ hden
  rw [hmul, Int.cast_natCast, Rat.cast_def,
    mul_div_cancel₀ _ (Nat.cast_ne_zero.mpr q.den_ne_zero)]

private theorem place_aeval_mem_and_eq [CharZero K] [CharZero F] (hq : ∀ q : ℚ, (q : K) ∈ φ.A)
    {a : K} (ha : a ∈ φ.A) (P : Polynomial ℚ) :
    Polynomial.aeval a P ∈ φ.A ∧ φ.val (Polynomial.aeval a P) = Polynomial.aeval (φ.val a) P := by
  induction P using Polynomial.induction_on' with
  | add p p' hp hp' =>
    simp only [map_add]
    exact ⟨add_mem hp.1 hp'.1, by rw [φ.has_value_at_add hp.1 hp'.1, hp.2, hp'.2]⟩
  | monomial n c =>
    simp only [Polynomial.aeval_monomial, eq_ratCast]
    exact ⟨mul_mem (hq c) (pow_mem ha n),
      by rw [φ.residue_congr_mul (hq c) (pow_mem ha n), rat_cast_mem_and_val φ c (hq c), φ.valuation_bound_of_curve_expansion ha]⟩

end Values

section Field

private theorem algebraic_of_integer_polynomial_root {K : Type} [Field K] [CharZero K] {μ : MvPolynomial Unit ℤ}
    (hμ : μ ≠ 0) {t : K} (ht : aeval (fun _ => t) μ = 0) : IsAlgebraic ℚ t := by
  have key : (Polynomial.aeval t).comp (uniqueAlgEquiv ℤ Unit).toAlgHom = aeval fun _ : Unit => t :=
    MvPolynomial.algHom_ext fun _ => by simp
  have int_109 : IsAlgebraic ℤ t := ⟨uniqueAlgEquiv ℤ Unit μ,
    fun h => hμ ((uniqueAlgEquiv ℤ Unit).injective (h.trans (map_zero _).symm)), by
    rw [← ht, ← key]; rfl⟩
  exact int_109.extendScalars (IsFractionRing.injective ℤ ℚ)

private theorem algebraic_of_specialization {k K F σ : Type} [Field k] [NumberField k] [Field K]
    [CharZero K] [Field F] [CharZero F] [Algebra k F] (θ : k) (w : σ → K) (x : σ → F)
    (hspec : Specialises_1 w x) (i : σ) (hx : x i = algebraMap k F θ)
    (halg : IsAlgebraic ℚ (w i)) : Polynomial.aeval (w i) (minpoly ℚ θ) = 0 := by
  have hint : IsIntegral ℚ (w i) := halg.isIntegral
  obtain ⟨b, h_le_6898, hb⟩ :=
    IsLocalization.integerNormalization_spec (nonZeroDivisors ℤ) (minpoly ℚ (w i))
  set h_loc_21767 := IsLocalization.integerNormalization (nonZeroDivisors ℤ) (minpoly ℚ (w i))
  have h0 : Polynomial.aeval (w i) h_loc_21767 = 0 :=
    IsLocalization.integerNormalization_aeval_eq_zero _ _ (minpoly.aeval ℚ (w i))
  have hw : aeval w (Polynomial.aeval (X i : MvPolynomial σ ℤ) h_loc_21767) = 0 := by
    rw [← Polynomial.aeval_algHom_apply, aeval_X, h0]
  have hF : Polynomial.aeval (algebraMap k F θ) h_loc_21767 = 0 := by
    have := hspec _ hw
    rwa [← Polynomial.aeval_algHom_apply, aeval_X, hx] at this
  have hQ : Polynomial.aeval (algebraMap k F θ) (minpoly ℚ (w i)) = 0 := by
    have h1 : Polynomial.aeval (algebraMap k F θ) (h_loc_21767.map (algebraMap ℤ ℚ)) = 0 := by
      rwa [Polynomial.aeval_map_algebraMap]
    rw [hb] at h1
    have analytic_polynomial_condition_of_special_linear : (b : ℚ) ≠ 0 := Int.cast_ne_zero.mpr (nonZeroDivisors.ne_zero h_le_6898)
    rw [← IsScalarTower.algebraMap_smul ℚ b, map_smul, smul_eq_zero] at h1
    exact h1.resolve_left analytic_polynomial_condition_of_special_linear
  have h_ne_zero_1249 : Polynomial.aeval θ (minpoly ℚ (w i)) = 0 := by
    apply (algebraMap k F).injective
    rw [map_zero, ← Polynomial.aeval_algebraMap_apply]
    exact hQ
  rw [← minpoly.eq_of_irreducible_of_monic (minpoly.irreducible hint) h_ne_zero_1249 (minpoly.monic hint)]
  exact minpoly.aeval ℚ (w i)

private theorem exists_algebra_hom_on_generated_subalgebra {k K : Type} [Field k] [NumberField k] [Field K] [CharZero K] {θ : k}
    (hθ : IntermediateField.adjoin ℚ {θ} = ⊤) {t : K} (ht : Polynomial.aeval t (minpoly ℚ θ) = 0) :
    ∃ ψ : k →ₐ[ℚ] K, ψ θ = t := by
  have hint : IsIntegral ℚ θ := Algebra.IsIntegral.isIntegral θ
  let pb := IntermediateField.adjoin.powerBasis hint
  have hgen : minpoly ℚ pb.gen = minpoly ℚ θ := by simp [pb, IntermediateField.minpoly_gen]
  let e : k ≃ₐ[ℚ] IntermediateField.adjoin ℚ {θ} :=
    IntermediateField.topEquiv.symm.trans (IntermediateField.equivOfEq hθ.symm)
  have ht' : Polynomial.aeval t (minpoly ℚ pb.gen) = 0 := by rw [hgen]; exact ht
  refine ⟨(pb.lift t ht').comp e.toAlgHom, ?_⟩
  have he : e θ = pb.gen := Subtype.ext rfl
  change pb.lift t ht' (e θ) = t
  rw [he, PowerBasis.lift_gen]

private theorem jacobian_minor_det_ne_zero {ι K : Type} [Fintype ι] [DecidableEq ι] [Field K]
    {T : Finset ι} {ρ : ι → MvPolynomial ι ℤ} {w : ι → K} (h : polynomial_coordinate_family_condition T ρ w) :
    (Matrix.of fun i j : {l // l ∉ T} => aeval w (pderiv (j : ι) (ρ i))).det ≠ 0 := by
  intro dif_105
  obtain ⟨v, wed_100, h_loc_24619⟩ := Matrix.exists_mulVec_eq_zero_iff.mpr dif_105
  let V : ι → K := fun l => if hl : l ∈ T then 0 else v ⟨l, hl⟩
  have hV : V = 0 := by
    refine h.2 V (fun l hl => by simp [V, hl]) fun i hi => ?_
    have hi' := congrFun h_loc_24619 ⟨i, hi⟩
    simp only [Matrix.mulVec, dotProduct, Matrix.of_apply, Pi.zero_apply] at hi'
    rw [← hi', ← Fintype.sum_subtype_add_sum_subtype (· ∈ T)]
    rw [Finset.sum_eq_zero (fun l _ => by simp [V, l.2]), zero_add]
    refine Finset.sum_congr rfl fun l _ => ?_
    simp [V, l.2, mul_comm]
  apply wed_100
  funext j
  simpa [V, j.2] using congrFun hV j.1

end Field

theorem number_field_polynomial_size_bound {G : ℕ → ℕ} (hG : Num_100 G) (h_loc_23921 : Pol_100.EquivariantRadialContraction G)
    (hlift : Field.independent_specialization) (hgen : Field.coordinate_condition_of_specialization) (htan : Field.uniform_polynomial_condition)
    (h_loc_7363 : Field.log_height_bound_of_nonvanishing G) {g : ℕ} {k : Type} [Field k] [NumberField k] {θ : k}
    (hθ : IntermediateField.adjoin ℚ {θ} = ⊤)
    (hμ : ∃ μ : MvPolynomial Unit ℤ, μ ≠ 0 ∧ Bounded_1 g μ ∧ aeval (fun _ => θ) μ = 0)
    (hr : r + 1 ≤ g) {ι : Type} (ρ : ι → MvPolynomial (Fin (r + 1)) k) (deg : ι → ℕ)
    (hρ : ∀ i, (ρ i).IsHomogeneous (deg i)) (h_loc_4894 : ∀ i, ∃ q, Bounded_1 g q ∧ specialise_1 θ q = ρ i)
    (qs : MvPolynomial (Option (Fin (r + 1))) ℤ) (hq : Bounded_1 g qs) {e : ℕ} (he : e ≤ g)
    {F : Type} [Field F] [NumberField F] [Algebra k F] (z : Fin (r + 1) → F)
    (hz : ∀ i, aeval z (ρ i) = 0) (o : Fin (r + 1)) (ho : z o ≠ 0) (B : Finset (Fin (r + 1)))
    (hB : ∀ b, b ∈ B ↔ z b ≠ 0) :
    ∃ μ' : MvPolynomial Unit ℤ, Bounded_1 (G g) μ' ∧ aeval (fun _ => θ) μ' = 0 ∧
      Nonempty (PolynomialSpecializationData G θ ρ μ' qs e z o B (G g)) := by
  classical
  have hnorm : Pol_100.rational_matrix_height_condition G := h_loc_23921.norm
  have h_loc_11860 : Pol_100.IsIntegralPlanePresentation G := h_loc_23921.quotient_jacobian_relation
  have h_ne_zero_117 : ∀ b ∈ B, z b / z o ≠ 0 := fun b hb => div_ne_zero ((hB b).1 hb) ho
  obtain ⟨μ', h_loc_6980, h_arg_12497, h_mem_1411, noe_100, hcard⟩ := specialization_bound_of_polynomial_relation (B := B) hG hμ qs hq he hr
    (fun l => z l / z o) o (div_self ho) h_ne_zero_117
  refine ⟨μ', h_loc_6980, h_arg_12497, ?_⟩
  obtain ⟨S⟩ := finite_polynomial_independence_criterion (growth_index G) hlift hgen htan h_loc_11860 h_mem_1411 noe_100 hcard
  set x : marked_index_space r B → F := marked_coordinates θ qs e z o with hx
  have hrel : ∀ i ∉ coordinate_fiber (B := B) o, aeval S.w (auxiliary_substitution_1 μ' qs e o i) = 0 := fun i hi => by
    rw [← S.keep i hi]
    exact S.rel i fun h => hi (S.sub h)
  have h_loc_24287 : (marked_index_space.exists_aeval_compatible_specialization : marked_index_space r B) ∉ coordinate_fiber (B := B) o := by
    simp [coordinate_fiber, marked_index_space.exists_aeval_compatible_specialization, marked_index_space.exists_geometric_bound_of_generators]
  have h_ne_zero_298 : μ' ≠ 0 := by
    rintro rfl
    exact jacobian_minor_det_ne_zero h_mem_1411
      (Matrix.det_eq_zero_of_row_eq_zero ⟨marked_index_space.exists_aeval_compatible_specialization, h_loc_24287⟩ fun j => by
        simp [auxiliary_substitution_1, marked_index_space.exists_aeval_compatible_specialization])
  have h_loc_6160 : IsAlgebraic ℚ (S.w marked_index_space.exists_aeval_compatible_specialization) := algebraic_of_integer_polynomial_root h_ne_zero_298 (by
    simpa [auxiliary_substitution_1, marked_index_space.exists_aeval_compatible_specialization, aeval_rename, Function.comp_def] using hrel _ h_loc_24287)
  obtain ⟨ψ, hψ⟩ := exists_algebra_hom_on_generated_subalgebra (K := S.K) hθ
    (algebraic_of_specialization θ S.w x S.spec marked_index_space.exists_aeval_compatible_specialization rfl h_loc_6160)
  let _ : Algebra k S.K := ψ.toRingHom.toAlgebra
  have h_loc_16524 : algebraMap k S.K θ = S.w marked_index_space.exists_aeval_compatible_specialization := hψ
  have hwB : ∀ b : B, S.w (marked_index_space.exists_geometric_bound_of_generators b) ≠ 0 := fun b h0 => by
    have := S.spec (X (marked_index_space.exists_geometric_bound_of_generators b)) (by simpa using h0)
    simp only [aeval_X] at this
    exact h_ne_zero_117 b b.2 this
  have hquot : ∀ l (b : B),
      S.w (marked_index_space.exists_factor_cyclic_quotient l b) = S.w (marked_index_space.exists_geometric_bound_of_generators l) / S.w (marked_index_space.exists_geometric_bound_of_generators b) := fun l b => by
    have h := hrel (marked_index_space.exists_factor_cyclic_quotient l b) (by simp [coordinate_fiber, marked_index_space.exists_factor_cyclic_quotient, marked_index_space.exists_geometric_bound_of_generators])
    simp only [auxiliary_substitution_1, marked_index_space.exists_factor_cyclic_quotient, map_sub, map_mul, aeval_X, sub_eq_zero] at h
    exact eq_div_of_mul_eq (hwB b) h
  have hshift : ∀ l (b : B), S.w (marked_index_space.shift l b) = 1 + S.w (marked_index_space.exists_factor_cyclic_quotient l b) := fun l b => by
    have h := hrel (marked_index_space.shift l b) (by simp [coordinate_fiber, marked_index_space.shift, marked_index_space.exists_geometric_bound_of_generators])
    simp only [auxiliary_substitution_1, marked_index_space.shift, marked_index_space.exists_factor_cyclic_quotient, map_sub, map_one, aeval_X] at h
    simp only [marked_index_space.shift, marked_index_space.exists_factor_cyclic_quotient]
    linear_combination h
  have height_ratio_le : ∀ b : B,
      S.w (marked_index_space.exists_etale_principal_quotient b) = aeval S.w (reindex_auxiliary_polynomial qs) / S.w (marked_index_space.exists_geometric_bound_of_generators b) ^ e := fun b => by
    have h := hrel (marked_index_space.exists_etale_principal_quotient b) (by simp [coordinate_fiber, marked_index_space.exists_etale_principal_quotient, marked_index_space.exists_geometric_bound_of_generators])
    simp only [auxiliary_substitution_1, marked_index_space.exists_etale_principal_quotient, map_sub, map_mul, map_pow, aeval_X, sub_eq_zero] at h
    exact eq_div_of_mul_eq (pow_ne_zero _ (hwB b)) h
  have bounded_field_representation_one : S.w (marked_index_space.exists_geometric_bound_of_generators o) = 1 := by
    have h := hrel (marked_index_space.exists_geometric_bound_of_generators o) (by simp [coordinate_fiber, marked_index_space.exists_geometric_bound_of_generators])
    simpa [auxiliary_substitution_1, marked_index_space.exists_geometric_bound_of_generators, sub_eq_zero] using h
  have hadj : IntermediateField.adjoin k (Set.range fun l => S.w (marked_index_space.exists_geometric_bound_of_generators l)) = ⊤ := by
    set L := IntermediateField.adjoin k (Set.range fun l => S.w (marked_index_space.exists_geometric_bound_of_generators l))
    have h_loc_18213 : ∀ l, S.w (marked_index_space.exists_geometric_bound_of_generators l) ∈ L := fun l =>
      IntermediateField.subset_adjoin k _ ⟨l, rfl⟩
    have h_mem_679 : S.w marked_index_space.exists_aeval_compatible_specialization ∈ L := h_loc_16524 ▸ L.algebraMap_mem θ
    have hmem : ∀ i, S.w i ∈ L := by
      rintro (⟨⟩ | l | ⟨l, b⟩ | ⟨l, b⟩ | b)
      · exact h_mem_679
      · exact h_loc_18213 l
      · exact (hquot l b).symm ▸ div_mem (h_loc_18213 l) (h_loc_18213 b)
      · exact (hshift l b).symm ▸ (hquot l b).symm ▸
          add_mem (one_mem L) (div_mem (h_loc_18213 l) (h_loc_18213 b))
      · refine (height_ratio_le b).symm ▸ div_mem ?_ (pow_mem (h_loc_18213 b) e)
        rw [specialization_marked_coordinates]
        exact eval₂_mem (f := algebraMap ℤ S.K)
          (fun _ _ => by rw [eq_intCast]; exact intCast_mem L _)
          fun o' => by cases o' <;> simp [h_mem_679, h_loc_18213]
    have hle : gen S.w ≤ L.restrictScalars ℚ :=
      IntermediateField.adjoin_le_iff.mpr (by rintro _ ⟨i, rfl⟩; exact hmem i)
    rw [S.gen_eq_top] at hle
    exact eq_top_iff.mpr fun y _ => (IntermediateField.mem_restrictScalars ℚ).mp (hle trivial)
  let Z : PointedFieldExtension k r :=
    { K := S.K, algebra := ψ.toRingHom.toAlgebra, ξ := fun l => S.w (marked_index_space.exists_geometric_bound_of_generators l), o := o,
      one := bounded_field_representation_one, adjoin := hadj, n := S.T.card, D := S.D.reindex S.T.equivFin }
  have hinj : Function.Injective
      fun o' : Option (Fin (r + 1)) => o'.elim (marked_index_space.exists_aeval_compatible_specialization : marked_index_space r B) marked_index_space.exists_geometric_bound_of_generators := by
    rintro (_ | a) (_ | a') h <;> simp_all [marked_index_space.exists_aeval_compatible_specialization, marked_index_space.exists_geometric_bound_of_generators]
  have h_le_6292 : G^[1 + 3] S.m ≤ growth_index G S.m := hG.iterate_le_size_add_mul (by norm_num) le_rfl
  have h_le_8839 : G^[12 + 3] S.m ≤ growth_index G S.m := hG.iterate_le_size_add_mul (by norm_num) le_rfl
  have hgm : g ≤ G^[1 + 1] S.m :=
    (hG.le_iterate_of_growth 1 g).trans (S.index_and_power_bounds.trans (hG.le_iterate_of_growth 2 S.m))
  have h_loc_9169 : ∀ i, aeval Z.ξ (ρ i) = 0 := fun i => by
    obtain ⟨q, hqb, h_lt_1147⟩ := h_loc_4894 i
    have hζ : aeval x (reindex_auxiliary_polynomial q) = 0 := by
      rw [specialization_marked_coordinates]
      have h1 : aeval (fun l => z l / z o) (ρ i) = 0 := by
        have := (hρ i).aeval_smul_of_homogeneous (z o)⁻¹ z
        simp only [hz i, mul_zero] at this
        simpa [div_eq_inv_mul] using this
      rw [← h_lt_1147, aeval_specialise θ q (fun l => z l / z o)] at h1
      exact h1
    have h_loc_12276 := S.polynomial_window_estimate hG 1 h_le_6292 hnorm h_loc_11860 hgen hcard (reindex_auxiliary_polynomial q)
      ((hqb.rename _).mono hgm) hζ
    rw [specialization_marked_coordinates] at h_loc_12276
    change aeval (fun l => S.w (marked_index_space.exists_geometric_bound_of_generators l)) (ρ i) = 0
    rw [← h_lt_1147, aeval_specialise θ q (fun l => S.w (marked_index_space.exists_geometric_bound_of_generators l)), h_loc_16524]
    exact h_loc_12276
  have h_loc_6125 : ∀ 𝒢 : Finset Z.K, Field.subgroup_growth_condition (G^[12] S.m) (fun t : S.T => S.w t) 𝒢 →
      ∃ φ : w_arith.V.FieldValuedPoint Z.K F, Z.field_valued_point_coordinate_condition 𝒢 z φ ∧ ∀ i, S.w i ∈ φ.A ∧ φ.val (S.w i) = x i := by
    intro 𝒢 h𝒢
    obtain ⟨φ, hme_101, h_lt_62, h_le_4957⟩ :=
      S.cone_condition_of_prime_windows hG 12 (by norm_num) h_le_8839 hnorm h_loc_11860 hgen h_loc_7363 hcard 𝒢 h𝒢
    refine ⟨φ, ⟨ho, hme_101, fun l => h_lt_62 (marked_index_space.exists_geometric_bound_of_generators l), fun c => ?_⟩, h_lt_62⟩
    have htop : Algebra.adjoin ℚ {θ} = ⊤ :=
      (IntermediateField.adjoin_simple_eq_top_iff_of_isAlgebraic
        (Algebra.IsAlgebraic.isAlgebraic θ)).mp hθ
    obtain ⟨P, rfl⟩ : ∃ P : Polynomial ℚ, Polynomial.aeval θ P = c := by
      have hc : c ∈ Algebra.adjoin ℚ {θ} := htop ▸ Algebra.mem_top
      rw [Algebra.adjoin_singleton_eq_range_aeval] at hc
      exact (AlgHom.mem_range _).mp hc
    have h_loc_13337 :
        algebraMap k Z.K (Polynomial.aeval θ P) = Polynomial.aeval (S.w marked_index_space.exists_aeval_compatible_specialization) P := by
      rw [← hψ]
      exact (Polynomial.aeval_algHom_apply ψ θ P).symm
    rw [h_loc_13337, ← Polynomial.aeval_algebraMap_apply]
    obtain ⟨h_loc_5377, h_loc_5400⟩ := h_lt_62 marked_index_space.exists_aeval_compatible_specialization
    obtain ⟨h_loc_6093, h_mem_1051⟩ := place_aeval_mem_and_eq φ h_le_4957 h_loc_5377 P
    exact ⟨h_loc_6093, h_mem_1051.trans (by rw [h_loc_5400]; rfl)⟩
  exact ⟨⟨Z, rfl, S.T, S.ρ, S.m, S.le, S.index_and_power_bounds, S.sub, S.keep, S.etale, S.bounded,
    S.not_exceptional, S.w, fun l => rfl, h_loc_16524.symm, S.spec, S.rel, S.indep, S.T.equivFin.symm,
    fun s t => by
      simp only [Z, Basis.reindex_apply]
      rw [S.dual]
      simp [(Equiv.injective _).eq_iff], S.size, h_loc_9169, h_loc_6125⟩⟩

end EffectiveForm_1

end Corollaries_1.GeneratedCotangent_1
