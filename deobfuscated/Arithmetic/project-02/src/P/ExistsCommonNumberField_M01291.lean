import P.IntegerIntegralityProperty_M50859
import P.DedekindBoundHolds_M55103
import P.ModelLiftingPrinciples_M58238
import P.MatrixSplittingConditions_M70414
import P.ExistsPrimeLeOfDerivativeDetNotMem_M88120

noncomputable section
namespace w_arith.SmoothCurve_1.CyclicInvariantDivisor
open PolynomialLinearAlgebra_1 CategoryTheory AlgebraicGeometry Module NumberField
open scoped LaurentSeries

variable {F : Type} [Field F]

theorem exists_function_with_unique_pole {K : Type} [Field K] [Algebra F K] (j : K →ₐ[F] F⸨X⸩) (a : regular_away_from_pole_algebra j) : ∃ f, j f = a.1 := by
  have : regular_away_from_pole_algebra j ≤ j.range := Algebra.adjoin_le (by
    rintro _ ⟨f, -, rfl⟩
    exact ⟨f, rfl⟩)
  exact this a.2

theorem eq_zero_of_inv_mem_of_valuation_lt_one {K : Type} [Field K] (W : ValuationSubring K) {f : K} (h : f⁻¹ ∈ W) (h1 : W.valuation f < 1) :
    f = 0 := by
  by_contra hf
  have h7 := map_mul W.valuation f f⁻¹
  rw [mul_inv_cancel₀ hf, map_one] at h7
  exact absurd (h7.trans_le (mul_le_of_le_one_right' ((W.valuation_le_one_iff _).2 h))) (not_le.2 h1)

section
variable (hG : witt_homogeneous_certificate.ValuationChainHypotheses) {C : SmoothCurve_1 F}
include hG

theorem is_closed_singleton_of_regular {y : C.X} {f : C.field} (hf : f ≠ 0) (h : regular_at_point y f) : IsClosed {y} := by
  obtain ⟨-, e, he⟩ := hG.dedekind_domain_data_1 F C
  obtain ⟨h1, h2, -⟩ := hG.frobenius_lift_approximation F C y _ (he y).1
  exact h2.2 fun ht => hf (eq_zero_of_inv_mem_of_valuation_lt_one _ (by rw [ht]; trivial) ((h1 f).1 h))

theorem sum_derivation_det_eq_zero {y : C.X} {f : C.field} {c : F} (h : regular_at_point y (f - algebraMap F _ c)) :
    regular_at_point y f ↔ c = 0 := by
  refine ⟨fun hf => ?_, fun hc => by simpa [hc] using h⟩
  obtain ⟨-, e, he⟩ := hG.dedekind_domain_data_1 F C
  obtain ⟨h1, -⟩ := hG.frobenius_lift_approximation F C y _ (he y).1
  have h2 := Valuation.map_sub_lt _ ((h1 _).1 hf) ((h1 _).1 h)
  rw [sub_sub_cancel] at h2
  exact (map_eq_zero _).1 (eq_zero_of_inv_mem_of_valuation_lt_one _ (by rw [← map_inv₀]; exact (e y).2 _) h2)

variable [PerfectField F]

theorem parametrization_of_codim_one {x : C.FieldValuedPoint} {j} (hj : is_local_expansion x j) {z : C.X} (h h') : ∃ J, (Pair.mk C x {z} h h').regular_ideal_condition j J ∧
    J ≠ ⊥ ∧ J.IsRadical ∧ Module.Finite F (regular_away_from_pole_algebra j ⧸ J) ∧ 0 < finrank F (regular_away_from_pole_algebra j ⧸ J) ∧
      0 < C.hom.residueDegree z := by
  obtain ⟨hA, J, blo_104, h0, hr, hd⟩ := hG.field_property F (Pair.mk C x {z} h h') j hj
  have := valuation_operator_compatibility.CartierDivisor.integer_integrality_property hG.cells F _ _ J hA h0
  have eva_108 : J ≠ ⊤ := fun ht => by
    have h1 := (blo_104 1 1 (map_one j)).1 (by rw [ht]; trivial) z (Finset.mem_singleton_self z)
    refine one_ne_zero ((sum_derivation_det_eq_zero hG (c := 1) ?_).1 h1)
    exact ⟨0, zero_mem _, by simp⟩
  have := Ideal.Quotient.nontrivial_iff.2 eva_108
  have hp : 0 < finrank F (regular_away_from_pole_algebra j ⧸ J) := finrank_pos
  exact ⟨J, blo_104, h0, hr, inferInstance, hp, hp.trans_eq (hd.trans (Finset.sum_singleton _ _))⟩

theorem mem_locus_of_regularity {P : Pair F} {j I} (hj : is_local_expansion P.x j) (hI : P.regular_ideal_condition j I) {z : P.C.X}
    (hz : z ≠ P.x.exists_balanced_affine_rescaling) (h : ∀ f (a : regular_away_from_pole_algebra j), j f = a.1 → a ∈ I → regular_at_point z f) : z ∈ P.Δ := by
  by_contra hn
  obtain ⟨-, I', hI', h0, -, hd⟩ := hG.field_property F P j hj
  obtain rfl : I = I' := Ideal.ext fun a => by
    obtain ⟨f, hf⟩ := exists_function_with_unique_pole j a
    rw [hI f a hf, hI' f a hf]
  obtain ⟨a, ha, ha0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot h0
  obtain ⟨f, hf⟩ := exists_function_with_unique_pole j a
  have hc : IsClosed {z} := is_closed_singleton_of_regular hG (fun e => ha0 (Subtype.ext (by simpa [e] using hf.symm))) (h f a hf ha)
  obtain ⟨-, J, blo_104, -, -, hd'⟩ := hG.field_property F ⟨P.C, P.x, P.Δ.cons z hn, by
    simpa using ⟨hc, P.closed⟩, by simpa using ⟨hz.symm, P.off⟩⟩ j hj
  obtain rfl : I = J := Ideal.ext fun a => by
    obtain ⟨f, hf⟩ := exists_function_with_unique_pole j a
    rw [blo_104 f a hf]
    exact ⟨fun ha => (Finset.forall_mem_cons hn _).2 ⟨h f a hf ha, (hI f a hf).1 ha⟩,
      fun wed_100 => (hI f a hf).2 fun y hy => wed_100 y (Finset.mem_cons_of_mem (hb := hn) hy)⟩
  obtain ⟨-, -, -, -, -, -, hp⟩ := parametrization_of_codim_one hG hj (z := z) (by simpa using hc) (by simpa using hz.symm)
  have : P.residue_degree_eq_finrank_of_surjective = P.C.hom.residueDegree z + P.residue_degree_eq_finrank_of_surjective := hd.symm.trans (hd'.trans (Finset.sum_cons hn))
  omega

end

variable {E : Type} [Field E] [Algebra F E] {P : Pair F} {C' : SmoothCurve_1 E} {p : C'.X ⟶ P.C.X} {x' : C'.FieldValuedPoint}
  {j : P.C.field →ₐ[F] F⸨X⸩} {I : Ideal (regular_away_from_pole_algebra j)}

variable (p x' j) in
structure Lift (i : P.C.field →+* C'.field) (j' : C'.field →ₐ[E] E⸨X⸩) : Prop where
  above : is_local_expansion x' j'
  ring : regular_away_from_pole_algebra j' = exists_countable_compatible_extension (regular_away_from_pole_algebra j) E
  map : ∀ f, j' (i f) = (j f).map (algebraMap F E)
  frobenius_lift_approximation : ∀ y f, regular_at_point y (i f) ↔ regular_at_point (p y) f
  fibre : ∀ y, p y = P.x.exists_balanced_affine_rescaling ↔ y = x'.exists_balanced_affine_rescaling

theorem Lift.map_regular_of_eq {i j'} (L : Lift p x' j i j') {f} {a : regular_away_from_pole_algebra j} (h : j f = a.1) :
    j' (i f) = (up L.ring a).1 := by rw [L.map, up_apply_1, h]

section
variable [NumberField F] [NumberField E] (hG : witt_homogeneous_certificate.ValuationChainHypotheses)
include hG

omit [NumberField E] in
theorem Lift.valuation_base_change_of_order_one {i j'} (L : Lift p x' j i j') (hj : is_local_expansion P.x j) (hI : P.regular_ideal_condition j I) {w : C'.X}
    (hw : w ≠ x'.exists_balanced_affine_rescaling) : p w ∈ P.Δ ↔ ∀ f (a : regular_away_from_pole_algebra j), j f = a.1 → a ∈ I → regular_at_point w (i f) :=
  ⟨fun h f a hf ha => (L.frobenius_lift_approximation w f).2 ((hI f a hf).1 ha _ h),
    fun h => mem_locus_of_regularity hG hj hI (mt (L.fibre w).1 hw) fun f a hf ha => (L.frobenius_lift_approximation w f).1 (h f a hf ha)⟩

variable (hE : number_field_absolute_value_condition_16)
include hE

theorem exists_common_number_field (hp : is_curve_cover p) (hx : p x'.exists_balanced_affine_rescaling = P.x.exists_balanced_affine_rescaling) (hj : is_local_expansion P.x j) :
    ∃ i j', Lift p x' j i j' := by
  have : Module.Finite F E := .of_restrictScalars_finite ℚ F E
  obtain ⟨i, h_arg_5318, reduction_parameter_top, h_arg_13169⟩ := hG.integral_subfield_condition F E P.C C' p hp
  let _ : Algebra P.C.field C'.field := i.toAlgebra
  let _ : Algebra F C'.field := ((algebraMap E C'.field).comp (algebraMap F E)).toAlgebra
  have : IsScalarTower F E C'.field := .of_algebraMap_eq fun _ => rfl
  have : IsScalarTower F P.C.field C'.field := .of_algebraMap_eq fun a => (h_arg_5318 a).symm
  obtain ⟨-, e, he⟩ := hG.dedekind_domain_data_1 E C'
  obtain ⟨j', h1, h2, h3⟩ := hE F P.C.field E C'.field (hG.words' F P.C).1 inferInstance reduction_parameter_top j hj.1
  have h4 : ∀ y, p y = P.x.exists_balanced_affine_rescaling → ∀ f, f ∈ (e y).1 ↔ 0 ≤ (j' f).order := fun y hy => h3 _ fun f => by
    change i f ∈ (e y).1.toSubring ↔ _
    rw [(he y).1, (h_arg_13169 y f).1, hy, hj.2]
  refine ⟨i, j', ⟨?_, fun f => ?_⟩, h2, h1, fun y f => (h_arg_13169 y f).2, fun y => ⟨fun hy => ?_, fun hy => hy ▸ hx⟩⟩
  · obtain ⟨t, ht⟩ := hj.1
    exact ⟨algebraMap _ _ t, by rw [h1, (map_order_and_leading_coeff _ _).1, ht]⟩
  · rw [← h4 _ hx, ← (he x'.exists_balanced_affine_rescaling).1]
    exact Iff.rfl
  · refine e.injective (Subtype.ext (SetLike.ext fun f => ?_))
    rw [h4 y hy, h4 _ hx]

theorem exists_injective_series_parameters {n : ℕ} (σ : P.MatrixSplittingConditions E n) (hj : is_local_expansion P.x j) (hI : P.regular_ideal_condition j I) :
    ∃ (i : _) (j' : _) (L : Lift σ.p σ.x j i j') (χ : Fin n → regular_away_from_pole_algebra j' →ₐ[E] E), Function.Injective χ ∧
      (∀ k, BoundedPowerSeriesSum j' (σ.y k) (χ k)) ∧ ∀ k, ∀ a ∈ I, χ k (up L.ring a) = 0 := by
  obtain ⟨i, j', L⟩ := exists_common_number_field hG hE σ.change σ.point hj
  obtain ⟨e, he⟩ := hG.values E σ.C σ.x j' L.above
  have hm : ∀ k, σ.p (σ.y k).exists_balanced_affine_rescaling ∈ P.Δ := fun k => σ.divisor.ge ⟨k, rfl⟩
  have hy : ∀ k, σ.y k ≠ σ.x := fun k h => P.off (by rw [← σ.point, ← h]; exact hm k)
  have wed_100 : ∀ k, BoundedPowerSeriesSum j' (σ.y k) (e ⟨_, hy k⟩) := fun k => (he ⟨_, hy k⟩ _).2 rfl
  refine ⟨i, j', L, fun k => e ⟨_, hy k⟩, fun k l h => σ.injective (congrArg Subtype.val (e.injective h)), wed_100,
    fun k a ha => ?_⟩
  obtain ⟨f, hf⟩ := exists_function_with_unique_pole j a
  exact (sum_derivation_det_eq_zero hG (wed_100 k _ _ (L.map_regular_of_eq hf))).1 ((L.frobenius_lift_approximation _ f).2 ((hI f a hf).1 ha _ (hm k)))

end

theorem field_condition_of_valuation_chain (hG : witt_homogeneous_certificate.ValuationChainHypotheses) (hE : number_field_absolute_value_condition_16) : spectral_sharp_mordell_condition := by
  intro F _ _ P E _ _ _
  obtain ⟨j, hj⟩ := (hG.valuation_field_data F P.C).1 P.x
  obtain ⟨hA, I, hI, h0, hr, hd⟩ := hG.field_property F P j hj
  have hfin := valuation_operator_compatibility.CartierDivisor.integer_integrality_property hG.cells F _ _ I hA h0
  obtain ⟨K, _, _, _, h_loc_16503, -, -, h_loc_20390, hk₀, -⟩ := valuation_operator_compatibility.CartierDivisor.dedekind_bound_holds F _ I hr hfin
  obtain ⟨M, _, _, _, _, _, _, _⟩ := DifferentialExactness.adjoin_base_change_eq_top.integral_extension_comparison F E K
  obtain ⟨ψ, hψ, hk⟩ : ∃ ψ : Fin (finrank F (regular_away_from_pole_algebra j ⧸ I)) → regular_away_from_pole_algebra j →ₐ[F] M, Function.Injective ψ ∧
      ∀ k, ∀ a ∈ I, ψ k a = 0 := ⟨_, (scalar_tower_comp_injective M).comp h_loc_20390, fun k a ha => by simp [hk₀ k a ha]⟩
  obtain ⟨a₀, ha₀, ha0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot h0
  obtain ⟨f₀, hf₀⟩ := exists_function_with_unique_pole j a₀
  have eq_zero_of_rat_mul_integral : f₀ ≠ 0 := fun e => ha0 (Subtype.ext (by simpa [e] using hf₀.symm))
  rw [← hd]
  refine ⟨fun n σ => ?_, M, inferInstance, inferInstance, inferInstance, inferInstance, inferInstance, ?_⟩
  · obtain ⟨i, j', L, χ, hχ, wed_100, hz⟩ := exists_injective_series_parameters hG hE σ hj hI
    refine le_antisymm (by simpa using elliptic_relation_descent (I := I) ((descent_map_injective L.ring).comp hχ) hz) ?_
    have : ∀ k, ∃ l, ψ k = exists_prime_le_of_derivative_det_not_mem L.ring ((Algebra.ofId E M).comp (χ l)) := fun k => by
      obtain ⟨θ, hθ⟩ := descend_relation_surjective hA.2.1 L.ring (ψ k)
      have blo_104 : ∀ a ∈ I, up L.ring a ∈ RingHom.ker θ := fun a ha => by
        rw [RingHom.mem_ker, ← descend_apply, hθ, hk k a ha]
      have hpr : (RingHom.ker θ).IsPrime := RingHom.ker_isPrime θ
      obtain ⟨Δ, h, h', hΔ⟩ := hG.ideal_field_property E σ.C σ.x j' (RingHom.ker θ) L.above (fun e => eq_zero_of_rat_mul_integral (by
        have h1 := blo_104 a₀ ha₀
        rw [e, Ideal.mem_bot] at h1
        simpa [h1] using L.map_regular_of_eq hf₀)) hpr.isRadical
      obtain ⟨l, -, hl⟩ := (hpr.inf_le' (s := Finset.univ) (f := fun l => RingHom.ker (χ l))).1 fun b hb => by
        obtain ⟨f, hf⟩ := exists_function_with_unique_pole j' b
        refine (hΔ f b hf).2 fun w hw => ?_
        obtain ⟨l, rfl⟩ := σ.divisor.le ((L.valuation_base_change_of_order_one hG hj hI fun e : w = _ => h' (e ▸ hw)).2 fun g a hg ha =>
          (hΔ _ _ (L.map_regular_of_eq hg)).1 (blo_104 a ha) w hw)
        exact (sum_derivation_det_eq_zero hG (wed_100 l f b hf)).2 (Finset.inf_le (f := fun l => RingHom.ker (χ l)) (Finset.mem_univ l) hb)
      refine ⟨l, hθ ▸ congrArg _ (AlgHom.ext fun b => ?_)⟩
      have h2 : θ (b - algebraMap E _ (χ l b)) = 0 := hl (by simp [RingHom.mem_ker])
      rw [map_sub, AlgHom.commutes, sub_eq_zero] at h2
      exact h2
    choose l hl using this
    simpa using Fintype.card_le_of_injective l fun k k' e => hψ (by rw [hl, hl, e])
  have : Module.Finite F M := .of_restrictScalars_finite ℚ F M
  obtain ⟨⟨C', p, hp⟩, hC⟩ := hG.sharp_mordell_conjecture_holds_3 F M P.C
  obtain ⟨-, e₀, he₀, -⟩ := hC C' p hp
  have hx : p (e₀ P.x).exists_balanced_affine_rescaling = P.x.exists_balanced_affine_rescaling := (he₀ P.x).ge rfl
  obtain ⟨i, j', L⟩ := exists_common_number_field hG hE hp hx hj
  obtain ⟨e, he⟩ := hG.values M C' _ j' L.above
  choose χ hχ using fun k => descend_relation_surjective hA.2.1 L.ring (ψ k)
  have wed_100 : ∀ k, BoundedPowerSeriesSum j' (e.symm (χ k)).1 (χ k) := fun k => (he _ _).2 (e.apply_symm_apply _).symm
  have hy : ∀ k, (e.symm (χ k)).1.exists_balanced_affine_rescaling ≠ (e₀ P.x).exists_balanced_affine_rescaling := fun k h =>
    (e.symm (χ k)).2 ((hG.finite_field_data M ⟨C', e₀ P.x, ∅, by simp, by simp⟩ 0).1 h)
  refine ⟨C', p, e₀ P.x, fun k => (e.symm (χ k)).1, hp, hx, fun k l h => hψ ?_, Set.Subset.antisymm (fun w hw => ?_) ?_⟩
  · rw [← hχ, ← hχ, e.symm.injective (Subtype.ext h)]
  · have hw' : w ≠ (e₀ P.x).exists_balanced_affine_rescaling := fun h => P.off (by rw [← hx, ← h]; exact hw)
    have hz := (L.valuation_base_change_of_order_one hG hj hI hw').1 hw
    have c1 : ∀ y ∈ ({w} : Finset C'.X), IsClosed {y} := by
      simpa using is_closed_singleton_of_regular hG ((map_ne_zero i).2 eq_zero_of_rat_mul_integral) (hz _ _ hf₀ ha₀)
    have c2 : (e₀ P.x).exists_balanced_affine_rescaling ∉ ({w} : Finset C'.X) := by simpa using hw'.symm
    obtain ⟨J, blo_104, -, h_loc_12550, h_ne_zero_1153, h_prime_5, -⟩ := parametrization_of_codim_one hG L.above c1 c2
    obtain ⟨N, _, _, _, θ, -, -, -, hθ, -⟩ := valuation_operator_compatibility.CartierDivisor.dedekind_bound_holds M _ J h_loc_12550 h_ne_zero_1153
    let _ : Algebra F N := ((algebraMap M N).comp (algebraMap F M)).toAlgebra
    have : IsScalarTower F M N := .of_algebraMap_eq fun _ => rfl
    obtain ⟨k, hk'⟩ := exists_algebraically_independent_subfamily_1 (I := I) ((scalar_tower_comp_injective N).comp hψ) (fun k a ha => by simp [hk k a ha])
      (ψ := exists_prime_le_of_derivative_det_not_mem L.ring (θ ⟨0, h_prime_5⟩)) fun a ha => by
        obtain ⟨f, hf⟩ := exists_function_with_unique_pole j a
        exact hθ _ _ ((blo_104 _ _ (L.map_regular_of_eq hf)).2 fun y hy => by
          rw [Finset.mem_singleton.1 hy]
          exact hz f a hf ha)
    have h3 : θ ⟨0, h_prime_5⟩ = (Algebra.ofId M N).comp (χ k) := descent_map_injective L.ring (hk'.trans (AlgHom.ext fun a =>
      congrArg (algebraMap M N) (congrArg (fun φ => φ a) (hχ k)).symm))
    refine ⟨k, Finset.mem_singleton.1 (mem_locus_of_regularity hG (P := ⟨C', e₀ P.x, {w}, c1, c2⟩) L.above blo_104 (hy k)
      fun f b hf hb => ?_)⟩
    have h4 := hθ ⟨0, h_prime_5⟩ b hb
    rw [h3] at h4
    exact (sum_derivation_det_eq_zero hG (wed_100 k f b hf)).2 ((map_eq_zero (algebraMap M N)).1 h4)
  · rintro _ ⟨k, rfl⟩
    refine (L.valuation_base_change_of_order_one hG hj hI (hy k)).2 fun f a hf ha => (sum_derivation_det_eq_zero hG (wed_100 k _ _ (L.map_regular_of_eq hf))).2 ?_
    rw [← descend_apply, hχ, hk k a ha]

theorem lifting_implies_field_condition : ModularIndependenceHypotheses → witt_homogeneous_certificate.ValuationChainHypotheses → witt_homogeneous_certificate.ModelLiftingPrinciples → spectral_sharp_mordell_condition := fun s hG _ =>
  field_condition_of_valuation_chain hG (s.core_condition_21 hG.toValuationGrowthHypotheses (s.structural_bound hG.toValuationGrowthHypotheses))

end w_arith.SmoothCurve_1.CyclicInvariantDivisor
