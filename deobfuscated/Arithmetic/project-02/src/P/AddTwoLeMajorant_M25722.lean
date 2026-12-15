module
public import P.GrowthDualityHypotheses_M48503
public import P.ExistsIndexFinsetAndFamily_M04444
public import P.PolynomialSpecializationSizeBound_M26876
public import P.MapAevalOfCommutes_M04124
import P.FgAdjoinAndIsTranscendenceBasis_M56140
import P.ExistsAnalyticInverseAdd_M16151

@[expose] public section

noncomputable section
namespace Corollaries_1.LogCotangent_1
open MvPolynomial w_arith.V.EffectiveForm_1

namespace growth_duality_valuation_comparison

private theorem map_aeval_of_commutes_1 {R A B σ : Type*} [CommRing R] [CommRing A] [CommRing B]
    [Algebra R A] [Algebra R B] (φ : A →+* B) (hφ : ∀ r, φ (algebraMap R A r) = algebraMap R B r)
    (g : σ → A) (P : MvPolynomial σ R) : φ (aeval g P) = aeval (fun s => φ (g s)) P := by
  rw [map_aeval, show φ.comp (algebraMap R A) = algebraMap R B from RingHom.ext hφ]
  rfl

theorem algebraic_independent_fraction_variables_1 {ι F : Type} [Field F] (T : Finset ι) (x : ι → F)
    (w : ι → MvPowerSeries T F)
    (h_mem_1890 : ∀ t : T, w t = algebraMap F (MvPowerSeries T F) (x t) + MvPowerSeries.X t) :
    AlgebraicIndependent F (fun t : T => algebraMap _ (FractionRing (MvPowerSeries T F)) (w t)) := by
  set K := FractionRing (MvPowerSeries T F)
  have hinj : Function.Injective (algebraMap (MvPowerSeries T F) K) := IsFractionRing.injective _ _
  rw [algebraicIndependent_iff]
  intro P hP
  have is_unit_of_matrix_base_change : aeval (fun t : T => algebraMap _ K (w t)) P = algebraMap _ K (aeval (fun t : T => w t) P) :=
    (map_aeval_of_commutes_1 (algebraMap _ K) (fun r => (IsScalarTower.algebraMap_apply F _ K r).symm) _ P).symm
  rw [is_unit_of_matrix_base_change, map_eq_zero_iff _ hinj] at hP
  simp only [h_mem_1890] at hP
  set Q : MvPolynomial T F := aeval (fun t : T => C (x t) + X t) P with h_loc_22225
  have hQ : MvPolynomial.coeToMvPowerSeries.ringHom Q =
      aeval (fun t : T => algebraMap F (MvPowerSeries T F) (x t) + MvPowerSeries.X t) P := by
    rw [h_loc_22225, map_aeval_of_commutes_1 _ (fun r => by simp [MvPowerSeries.algebraMap_apply])]
    refine congrArg (fun g => aeval g P) (funext fun t => ?_)
    simp [MvPowerSeries.algebraMap_apply]
  rw [hP, MvPolynomial.coeToMvPowerSeries.ringHom_apply, MvPolynomial.coe_eq_zero_iff] at hQ
  have hshift := map_aeval_of_commutes_1 (R := F)
    (aeval (fun t : T => (X t - C (x t) : MvPolynomial T F))).toRingHom
    (fun r => by simp) (fun t : T => (C (x t) + X t : MvPolynomial T F)) P
  rw [← h_loc_22225, hQ, map_zero] at hshift
  simpa using hshift.symm

theorem is_algebraic_adjoin_of_alg_of_size {E K τ : Type} [Field E] [CharZero E] [Field K] [Algebra E K] {y : τ → K}
    (hy : AlgebraicIndependent E y) {g : ℕ} {x : K} (hx : Alg_102 g y x) :
    IsAlgebraic (Algebra.adjoin E (Set.range y)) x := by
  obtain ⟨H, h_ne_zero_173, -, hH⟩ := hx
  refine not_not.mp fun h => h_ne_zero_173 ?_
  have hind := (hy.option_iff_transcendental x).mpr h
  refine MvPolynomial.map_injective (algebraMap ℤ E) (RingHom.injective_int _) (hind ?_)
  rw [aeval_map_algebraMap, map_zero, map_zero]
  exact hH

private theorem le_iterate_sequence_bound (w : ℕ → ℕ) (j m : ℕ) :
    m ≤ (GeneratedCotangent_1.EffectiveForm_1.sequence_bound_2 w)^[j] m :=
  Function.id_le_iterate_of_id_le (fun m => le_max_left m _) j m

theorem add_two_le_majorant_1 {G : ℕ → ℕ} (hG : Num_100 G) (b : ℕ) : b + 2 ≤ G b :=
  le_trans (Nat.le_self_pow (by omega) (b + 2)) (hG.2 b)

theorem self_le_prime_power_window {G : ℕ → ℕ} (hG : Num_100 G) (b : ℕ) : b ≤ G b :=
  le_trans (by omega) (add_two_le_majorant_1 hG b)

theorem iterate_max_le_iterate_mul {G : ℕ → ℕ} (hG : Num_100 G) (j b : ℕ) :
    (GeneratedCotangent_1.EffectiveForm_1.sequence_bound_2 fun M => G (max (G^[51] M) (G (G^[51] M))))^[j] b ≤ G^[54 * j] b := by
  have local_valuation_transfer_of_variable_family := self_le_prime_power_window hG
  have ten_101 : ∀ b, (b + 1) ^ (b + 1) ≤ G b := fun b =>
    le_trans (le_trans (Nat.pow_le_pow_left (by omega) _) (Nat.pow_le_pow_right (by omega) (by omega))) (hG.2 b)
  have hS : ∀ n b, G (G^[n] b) = G^[n + 1] b := fun n b => (Function.iterate_succ_apply' G n b).symm
  have h_loc_19368 : ∀ M, GeneratedCotangent_1.EffectiveForm_1.sequence_bound_2 (fun M => G (max (G^[51] M) (G (G^[51] M)))) M ≤
      G^[54] M := by
    intro M
    have hw : G (max (G^[51] M) (G (G^[51] M))) = G^[53] M := by
      rw [max_eq_right (local_valuation_transfer_of_variable_family _), hS, hS]
    simp only [GeneratedCotangent_1.EffectiveForm_1.sequence_bound_2, GeneratedCotangent_1.EffectiveForm_1.joint_bound, hw]
    refine max_le (Function.id_le_iterate_of_id_le local_valuation_transfer_of_variable_family 54 M) ?_
    exact (ten_101 _).trans (hS 53 M).le
  induction j with
  | zero => simp
  | succ j ih =>
    rw [Function.iterate_succ_apply', show 54 * (j + 1) = 54 + 54 * j by ring, Function.iterate_add_apply]
    exact (h_loc_19368 _).trans ((hG.1.iterate 54) ih)

theorem iterate_bound_le_majorant {G G' : ℕ → ℕ} (blo_104 : theta_locus_at 1 G G') (g j : ℕ) (hj : j ≤ g + 1) :
    G^[50] (G ((GeneratedCotangent_1.EffectiveForm_1.sequence_bound_2 fun M => G (max (G^[51] M) (G (G^[51] M))))^[j] (g + 1))) ≤
      G' g := by
  have hG := blo_104.1
  have local_valuation_transfer_of_variable_family := self_le_prime_power_window hG
  have h_le_5412 : jump_1 G g ≤ G' g := by simpa using blo_104.2 g
  refine le_trans ?_ h_le_5412
  have hmono := fun n => hG.1.iterate n
  have h_loc_18314 : 52 + 54 * j ≤ G^[99] g := by
    have hy : g + 2 ≤ G g := add_two_le_majorant_1 hG g
    have h4 : (G g + 2) ^ 4 ≤ G (G g) :=
      le_trans (Nat.pow_le_pow_right (by omega) (by omega)) (hG.2 (G g))
    have h_le_83 : 64 ≤ (G g + 2) ^ 3 := le_trans (by norm_num) (Nat.pow_le_pow_left (show 4 ≤ G g + 2 by omega) 3)
    have he : (G g + 2) ^ 4 = (G g + 2) ^ 3 * (G g + 2) := pow_succ _ _
    have h_loc_21002 : G^[2] g ≤ G^[99] g := Function.monotone_iterate_of_id_le local_valuation_transfer_of_variable_family (by norm_num : 2 ≤ 99) g
    have h2 : G^[2] g = G (G g) := rfl
    have hm := Nat.mul_le_mul_right (G g + 2) h_le_83
    nlinarith
  calc G^[50] (G ((GeneratedCotangent_1.EffectiveForm_1.sequence_bound_2 fun M => G (max (G^[51] M) (G (G^[51] M))))^[j] (g + 1)))
      = G^[51] ((GeneratedCotangent_1.EffectiveForm_1.sequence_bound_2 fun M => G (max (G^[51] M) (G (G^[51] M))))^[j] (g + 1)) :=
        (Function.iterate_succ_apply G 50 _).symm
    _ ≤ G^[51] (G^[54 * j] (g + 1)) := hmono 51 (iterate_max_le_iterate_mul hG j _)
    _ ≤ G^[51] (G^[54 * j] (G g)) := hmono 51 (hmono _ (le_trans (by omega) (add_two_le_majorant_1 hG g)))
    _ = G^[51 + 54 * j + 1] g := by rw [Function.iterate_add_apply, Function.iterate_add_apply, Function.iterate_one]
    _ ≤ G^[G^[99] g] g := Function.monotone_iterate_of_id_le local_valuation_transfer_of_variable_family (by omega) g

theorem aeval_map_eq_zero_iff {R A B σ : Type*} [CommRing R] [CommRing A] [CommRing B] [Algebra R A]
    [Algebra R B] (f : A →ₐ[R] B) (hf : Function.Injective f) (v : σ → A) (q : MvPolynomial σ R) :
    aeval (fun i => f (v i)) q = 0 ↔ aeval v q = 0 := by
  rw [← comp_aeval_apply, map_eq_zero_iff f hf]

theorem aeval_map_int_cast_1 {σ E B : Type*} [CommRing E] [CommRing B] [Algebra E B] (v : σ → B)
    (f : MvPolynomial σ ℤ) : aeval v (map (algebraMap ℤ E) f) = aeval v f :=
  aeval_map_algebraMap E v f

theorem aeval_int_independent_of_algebra {σ B : Type*} [CommRing B] (P Q : Algebra ℤ B) (v : σ → B) (f : MvPolynomial σ ℤ) :
    @aeval ℤ B σ _ _ P v f = @aeval ℤ B σ _ _ Q v f := by
  have : P = Q := Algebra.algebra_ext P Q fun r =>
    (eq_intCast (@algebraMap ℤ B _ _ P) r).trans (eq_intCast (@algebraMap ℤ B _ _ Q) r).symm
  subst this
  rfl

def adjoin_closure_coordinates (E : Type) {K ι : Type} [Field E] [Field K] [Algebra E K] (w : ι → K) :
    ι → AlgebraicClosure (IntermediateField.adjoin E (Set.range w)) :=
  fun l => IsScalarTower.toAlgHom E (IntermediateField.adjoin E (Set.range w))
    (AlgebraicClosure (IntermediateField.adjoin E (Set.range w)))
    ⟨w l, IntermediateField.subset_adjoin _ _ ⟨l, rfl⟩⟩

theorem aeval_lift_eq_zero_iff_1 {E K ι : Type} [Field E] [Field K] [Algebra E K] (w : ι → K)
    (q : MvPolynomial ι E) : aeval (adjoin_closure_coordinates E w) q = 0 ↔ aeval w q = 0 := by
  let L := IntermediateField.adjoin E (Set.range w)
  let weighted_norm_bound_descent : ι → L := fun l => ⟨w l, IntermediateField.subset_adjoin _ _ ⟨l, rfl⟩⟩
  exact (aeval_map_eq_zero_iff (IsScalarTower.toAlgHom E L (AlgebraicClosure L)) (algebraMap L _).injective weighted_norm_bound_descent q).trans
    (aeval_map_eq_zero_iff L.val Subtype.val_injective weighted_norm_bound_descent q).symm

theorem integral_over_adjoined_coordinates {E K ι : Type} [Field E] [Field K] [Algebra E K] (w : ι → K)
    (T : Finset ι) (hind : AlgebraicIndependent E fun t : T => adjoin_closure_coordinates E w t)
    (halg : ∀ l, IsAlgebraic (Algebra.adjoin E (Set.range fun t : T => adjoin_closure_coordinates E w t)) (adjoin_closure_coordinates E w l)) :
    IsTranscendenceBasis E fun t : T => adjoin_closure_coordinates E w t := by
  let L := IntermediateField.adjoin E (Set.range w)
  let Ω := AlgebraicClosure L
  rw [isTranscendenceBasis_iff_algebraicIndependent_isAlgebraic, ← IntermediateField.isAlgebraic_adjoin_iff_top]
  refine ⟨hind, ?_⟩
  set ThetaLevelHypotheses := IntermediateField.adjoin E (Set.range fun t : T => adjoin_closure_coordinates E w t)
  have h_loc_13403 : ∀ l, IsIntegral ThetaLevelHypotheses (adjoin_closure_coordinates E w l) := fun l =>
    (IntermediateField.isAlgebraic_adjoin_iff.2 (halg l)).isIntegral
  set N := IntermediateField.adjoin ThetaLevelHypotheses (Set.range (adjoin_closure_coordinates E w))
  haveI hN : Algebra.IsAlgebraic ThetaLevelHypotheses N :=
    IntermediateField.isAlgebraic_adjoin (by rintro _ ⟨l, rfl⟩; exact h_loc_13403 l)
  have hψ : ∀ y : L, algebraMap L Ω y ∈ N := by
    rintro ⟨y, hy⟩
    refine IntermediateField.adjoin_induction (F := E) (s := Set.range w)
      (p := fun y hy => algebraMap L Ω ⟨y, hy⟩ ∈ N) ?_ ?_ ?_ ?_ ?_ hy
    · rintro _ ⟨l, rfl⟩
      exact IntermediateField.subset_adjoin _ _ ⟨l, rfl⟩
    · intro r
      show algebraMap L Ω (algebraMap E L r) ∈ N
      rw [← IsScalarTower.algebraMap_apply]
      exact N.algebraMap_mem ⟨algebraMap E Ω r, ThetaLevelHypotheses.algebraMap_mem r⟩
    · intro y z hy hz h1 h2
      have e : (⟨y + z, add_mem hy hz⟩ : L) = ⟨y, hy⟩ + ⟨z, hz⟩ := rfl
      rw [e, map_add]
      exact add_mem h1 h2
    · intro y hy h1
      have e : (⟨y⁻¹, inv_mem hy⟩ : L) = (⟨y, hy⟩ : L)⁻¹ := rfl
      rw [e, map_inv₀]
      exact inv_mem h1
    · intro y z hy hz h1 h2
      have e : (⟨y * z, mul_mem hy hz⟩ : L) = ⟨y, hy⟩ * ⟨z, hz⟩ := rfl
      rw [e, map_mul]
      exact mul_mem h1 h2
  have h_loc_16675 : ∀ z : Ω, IsAlgebraic N z := by
    intro z
    letI : Algebra L N := ((algebraMap L Ω).codRestrict N hψ).toAlgebra
    haveI : IsScalarTower L N Ω := IsScalarTower.of_algebraMap_eq fun y => rfl
    exact (Algebra.IsAlgebraic.isAlgebraic (R := L) z).extendScalars (RingHom.injective _)
  haveI : Algebra.IsAlgebraic N Ω := ⟨h_loc_16675⟩
  exact Algebra.IsAlgebraic.trans ThetaLevelHypotheses N Ω

end growth_duality_valuation_comparison

theorem number_field_valuation_condition_holds_13 : number_field_valuation_condition_83 := by
  classical
  intro G G' blo_104 hT g ι E _ _ _ x hcard
  have hG : Num_100 G := blo_104.1
  have hL : Pol_100.EquivariantRadialContraction G := hT.1
  have h_lt_1275 : Field.coordinate_condition_of_specialization := hT.2.1
  have h_loc_8065 : polynomial_coordinate_family_condition (Finset.univ : Finset ι) (fun _ => (0 : MvPolynomial ι ℤ)) x :=
    ⟨fun i hi => absurd (Finset.mem_univ i) hi, fun v wed_100 _ => funext fun l => wed_100 l (Finset.mem_univ l)⟩
  obtain ⟨j, T, ρ, hj, -, hxs, hbs, -, hex⟩ :=
    GeneratedCotangent_1.EffectiveForm_1.exists_index_finset_and_family (m₀ := g + 1) h_loc_8065
      (fun i hi => absurd (Finset.mem_univ i) hi) (fun M => G (max (G^[51] M) (G (G^[51] M))))
  set M := (GeneratedCotangent_1.EffectiveForm_1.sequence_bound_2 fun M => G (max (G^[51] M) (G (G^[51] M))))^[j] (g + 1)
  have h_le_8841 : g + 1 ≤ M := growth_duality_valuation_comparison.le_iterate_sequence_bound _ _ _
  have h_le_5845 : Fintype.card ι ≤ M := hcard.trans h_le_8841
  have h_loc_5358 : M ≤ G^[51] M := Function.id_le_iterate_of_id_le (growth_duality_valuation_comparison.self_le_prime_power_window hG) _ _
  have hjc : j ≤ g + 1 := hj.trans ((Finset.card_le_univ _).trans hcard)
  obtain ⟨b, analytic_polynomial_condition_of_special_linear, h_loc_2699, hb⟩ := GeneratedCotangent_1.exists_power_series_solution_1 T ρ x hxs
  let K := FractionRing (MvPowerSeries T E)
  let w' : ι → K := fun l => algebraMap _ K (b l)
  have h_loc_16180 : AlgebraicIndependent E (fun t : T => w' t) :=
    growth_duality_valuation_comparison.algebraic_independent_fraction_variables_1 T x b h_loc_2699
  let Ω := AlgebraicClosure (IntermediateField.adjoin E (Set.range w'))
  let W : ι → Ω := growth_duality_valuation_comparison.adjoin_closure_coordinates E w'
  haveI : CharZero Ω := charZero_of_injective_algebraMap (algebraMap E Ω).injective
  have hlo_102 : ∀ q : MvPolynomial ι E, aeval W q = 0 ↔ aeval b q = 0 := fun q =>
    (growth_duality_valuation_comparison.aeval_lift_eq_zero_iff_1 w' q).trans
      (growth_duality_valuation_comparison.aeval_map_eq_zero_iff (IsScalarTower.toAlgHom E (MvPowerSeries T E) K)
        (IsFractionRing.injective (MvPowerSeries T E) K) b q)
  have h_loc_10631 : is_specialization_over E W x := by
    intro q hq
    have h := growth_duality_valuation_comparison.map_aeval_of_commutes_1 (R := E)
      (MvPowerSeries.constantCoeff : MvPowerSeries T E →+* E) (fun r => by simp [MvPowerSeries.algebraMap_apply]) b q
    rw [(hlo_102 q).1 hq, map_zero, show (fun s => MvPowerSeries.constantCoeff (b s)) = x from funext analytic_polynomial_condition_of_special_linear] at h
    exact h.symm
  have hspec : Specialises_1 W x := by
    intro f hf
    have h := h_loc_10631 (map (algebraMap ℤ E) f) ((growth_duality_valuation_comparison.aeval_map_int_cast_1 W f).trans hf)
    rwa [growth_duality_valuation_comparison.aeval_map_int_cast_1] at h
  have h_loc_7804 := fun i (hi : i ∉ T) => (growth_duality_valuation_comparison.aeval_map_int_cast_1 W (ρ i)).symm.trans
    ((hlo_102 _).2 ((growth_duality_valuation_comparison.aeval_map_int_cast_1 b (ρ i)).trans
      ((growth_duality_valuation_comparison.aeval_int_independent_of_algebra _ _ b (ρ i)).trans (hb i hi))))
  have h_loc_6808 : AlgebraicIndependent E (fun t : T => W t) := by
    let L := IntermediateField.adjoin E (Set.range w')
    have hL' : AlgebraicIndependent E
        (fun t : T => (⟨w' t, IntermediateField.subset_adjoin _ _ ⟨t, rfl⟩⟩ : L)) :=
      AlgebraicIndependent.of_comp L.val h_loc_16180
    exact hL'.map' (f := IsScalarTower.toAlgHom E L Ω) (algebraMap L Ω).injective
  have h_loc_16367 : AlgebraicIndependent ℚ (fun t : T => W t) := h_loc_6808.restrictScalars (algebraMap ℚ E).injective
  have h_loc_13885 := h_lt_1275 ι Ω E T ρ W x hspec h_loc_7804 hxs
  have hsize : ∀ l, Alg_102 (G M) (fun t : T => W t) (W l) := hL.quotient_jacobian_relation M ι Ω T ρ W h_le_5845 hbs h_loc_13885
  refine ⟨G M, Ω, inferInstance, inferInstance, inferInstance, W, T, ?_, ?_, h_loc_10631, ?_, hsize, ?_⟩
  · exact le_trans (by omega) (h_le_8841.trans (growth_duality_valuation_comparison.self_le_prime_power_window hG M))
  · exact growth_duality_valuation_comparison.iterate_bound_le_majorant blo_104 g j hjc
  · exact growth_duality_valuation_comparison.integral_over_adjoined_coordinates w' T h_loc_6808 fun l =>
      growth_duality_valuation_comparison.is_algebraic_adjoin_of_alg_of_size h_loc_6808 (hsize l)
  · intro h hh eva_108
    exact GeneratedCotangent_1.EffectiveForm_1.polynomial_specialization_size_bound hL.norm hL.quotient_jacobian_relation h_lt_1275 hxs
      (fun i hi => (hbs i hi).mono h_loc_5358) (h_le_5845.trans h_loc_5358) W hspec h_loc_7804 h_loc_16367 hex h hh eva_108

end Corollaries_1.LogCotangent_1
