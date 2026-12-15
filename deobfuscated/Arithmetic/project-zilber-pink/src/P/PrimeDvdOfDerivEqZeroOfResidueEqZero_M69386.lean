import P.DifferentialGeneratingSystem_M51343

set_option autoImplicit false
noncomputable section
namespace finite_scale_index.extended_lie_algebra.R
open period_coordinate_list.E IsLocalRing Polynomial
open Ideal.Quotient (mk mk_surjective)

variable {p n : ℕ} {R S B : Type} [CommRing R] [CommRing S] [CommRing B] {t : Fin n → R} {ι : R →+* S} {d : Fin n → Derivation ℤ S S}
theorem fderiv_eval_eq_sum_pderiv_1 (h : BoundedThetaHom t) (i : OrderedFamilyIso p ι) (hd : IsTraceDualFrame d (ι ∘ t)) (b : IsHausdorff (I p B) B) {θ : S →+* B} {δ : S →+ B} (l : ArithmeticCompatibility θ δ) (a : S) :
    δ a = ∑ j, δ (ι (t j)) * θ (d j a) := by
  let D : S →+ B := δ - .mk' (fun a => ∑ j, δ (ι (t j)) * θ (d j a)) (by simp [mul_add, Finset.sum_add_distrib])
  obtain ⟨d0, h0⟩ := (aev_100 n R t h).1
  refine sub_eq_zero.1 (exists_computable_phase_bound i.1 b pm D (fun z => (value_direct_sum_ge_log_card h h0 (φ := θ.comp ι) (δ := D.comp ι.toAddMonoidHom) (fun x y => ?_) z).trans ?_) a)
  · simp [D, l _ _, mul_add, Finset.sum_add_distrib, Finset.mul_sum, mul_sub, mul_comm, mul_left_comm]; ring
  · simp [D, show ∀ i j, d i (ι (t j)) = _ from hd, apply_ite θ]
theorem derivation_eq_zero_of_pow_eq_self (c : FilteredCoefficientConditions p S) (δ : Derivation ℤ S S) {q : ℕ} {τ : S} (a : p ∣ q) (e : τ ^ q = τ) : δ τ = 0 := by
  obtain ⟨k, rfl⟩ := a
  have := δ.leibniz_pow τ (p * k)
  rw [e] at this
  exact (exists_adjoin_coeffs_of_valuation_cover c (x := 1 - (p * k) • τ ^ (p * k - 1)) (by simp [ad_sq_sub_two_i_smul_ad_eq_zero (pm (A := S))])).mul_right_eq_zero.1 (by
    simp at this ⊢; linear_combination this)
theorem prime_dvd_of_deriv_eq_zero_of_residue_eq_zero {V : ValuationSubring ℂ} (hp : p.Prime) (wed_100 : V.valuation p < 1) (v : FilteredCoefficientConditions p V) (g : GradedFractionGenerators p t) (c : BoundedMatrixComparison p S) (i : OrderedFamilyIso p ι)
    (hd : IsTraceDualFrame d (ι ∘ t)) (x : S →+* V) {s : S} (s1 : ∀ j, d j s = 0) (s2 : residue V (x s) = 0) : (p : S) ∣ s := by_contra fun z => by
  obtain ⟨h, -, _⟩ := g
  have := quotient_domain_of_ordered_iso i
  have := residue_field_is_alg_closed (V := V)
  have := periodic_integer_function_attains_max hp
  let := Ideal.Quotient.field (I p ℤ)
  obtain ⟨f, f1, w, f2⟩ := hypersurface_bound_of_jacobian (split_invariant_frame_iff_etale_1.1 (show SplitInvariantFrame p (ev (ι ∘ t)) from map_witt_eval_1 ι t ▸ (etale_specialization_of_relations h).comp i.exists_unique_adic_variable_lift)) (mt period_domain_galois_compatibility.1 z)
  obtain ⟨a, ha⟩ := factorial_mem_prime_of_log_norm_bound (mk (I p ℤ)) mk_surjective (Int.castRingHom (ResidueField V)) fun r q => zero_dvd_iff.1 (exists_integral_regular_representation wed_100 ▸ exists_monic_division_degree_bound _ (period_domain_galois_compatibility.1 q))
  refine f1 (MvPolynomial.map_injective a a.injective (MvPolynomial.funext fun u => ?_ : f.map a = MvPolynomial.map a 0) ▸ map_zero _)
  obtain ⟨f, rfl⟩ := MvPolynomial.map_surjective _ (mk_surjective (I := I p ℤ)) f
  obtain ⟨w, rfl⟩ := mk_surjective w
  obtain ⟨w', e⟩ := quotient_eq_iff_dvd_sub.1 ((generic_point_map_mk f).symm.trans f2)
  choose u' hu using fun j => residue_surjective (u j)
  let P : Fin n → V[X] := fun j => C (x (ι (t j))) + C (u' j - x (ι (t j))) * X
  have k : FilteredCoefficientConditions p (PowerSeries V) := derivation_power_series_map_add (.refl _) v
  obtain ⟨θ, t1, t2⟩ := exists_power_series_lift_2 h (coeToPowerSeries.ringHom.comp (ev P)) (x.comp ι) (int_polynomial_hom_ext (by simp [P]))
  obtain ⟨θ, rfl, -⟩ := exists_countable_compatible_extension c.1 i k pm θ
  have : θ s = .C (x s) := PowerSeries.derivative.ext ((fderiv_eval_eq_sum_pderiv_1 h i hd k.toIsHausdorff (θ := θ) (δ := (PowerSeries.derivative (R := V)).toAddMonoidHom.comp
    θ.toAddMonoidHom) (fun a b => by simp [mul_comm]) s).trans (by simp [s1]))
    (DFunLike.congr_fun (ring_hom_ext_of_surjective_mod i.1 v.toIsHausdorff pm (g := PowerSeries.constantCoeff.comp θ) (RingHom.ext t1)) s)
  have e := congrArg (PowerSeries.map (residue V) ∘ θ) (eq_add_of_sub_eq e)
  simp only [Function.comp_apply, map_add, map_mul, this, PowerSeries.map_C, s2, map_natCast, map_zero, zero_mul, add_zero] at e
  rw [← map_natCast PowerSeries.C, exists_integral_regular_representation wed_100, map_zero, zero_mul, ← ev, ← map_witt_eval_1, show θ ((ι.comp (ev t)) f) = _ from DFunLike.congr_fun t2 f] at e
  rw [MvPolynomial.map_map, ha, MvPolynomial.eval_map, map_zero, map_zero]
  exact (DFunLike.congr_fun (int_polynomial_hom_ext (g := ev u) (g' := (evalRingHom 1).comp ((mapRingHom (residue V)).comp (ev P))) (by simp [P, hu])) f).trans
    ((congrArg (eval 1) (coe_eq_zero_iff.1 (polynomial_map_coe.trans e))).trans eval_zero)
theorem submodule_family_closed : derivation_constants_and_algebraic_agreement := fun p V n R _ t hp wed_100 v g S A _ _ ι d W j c hd a _ hW => by
  obtain ⟨c, i⟩ := aeval_eq_zero_iff_linear_tests.1 c
  have := g.2.2
  have := quotient_domain_of_ordered_iso i
  refine ⟨fun ζ => ?_, fun x x' e r l => (matrix_comparison_of_order_iso hp g c i).1 V (x.comp (Subring.subtype _)) (x'.comp (Subring.subtype _)) v.toIsHausdorff
    (fun q τ b u => ?_) ⟨r, l⟩⟩
  swap
  · replace u : τ.1 ^ q = τ := congrArg Subtype.val u
    have w := fun x => hW x τ fun _ => derivation_eq_zero_of_pow_eq_self c.2 _ b u
    have k : ∀ x : S →+* V, (⟨_, w x⟩ : W) ^ q = ⟨_, w x⟩ := fun x => Subtype.ext ((map_pow x _ q).symm.trans (congrArg x u))
    exact congrArg Subtype.val (eq_of_frobenius_fixed_of_map_eq b (k x) (k x') ((mk (I p A)).comp j) (ad_sq_sub_two_i_smul_ad_eq_zero pm) (congrArg (mk _) (e τ τ.2 _ _ rfl rfl)))
  let K : Subring S :=
    { carrier := {r | ∀ i, d i r = 0}, mul_mem' a b i := by simp [a i, b i], one_mem' i := by simp, add_mem' a b i := by simp [a i, b i]
      zero_mem' i := by simp, neg_mem' a i := by simp [a i] }
  obtain ⟨x, -, -, N, l, e⟩ := exists_algebraic_specialization_unit hp wed_100 g (r := 1) (mt period_domain_galois_compatibility.2 one_ne_zero)
  obtain ⟨x, rfl, -⟩ := exists_countable_compatible_extension c.1 i v pm x
  obtain ⟨shifted_commutator_sandwich_eq_zero, mul_106⟩ := exists_map_of_projective_relations hp (map_witt_eval_1 ι t ▸ (etale_specialization_of_relations g.1).comp i.exists_unique_adic_variable_lift) c K
    (fun r m i => c.1.1.mul_left_eq_zero_iff.1 (by simpa using m i))
    (fun r m => ⟨_, (monic_of_monic_specializations l).isPrimitive, prime_dvd_of_deriv_eq_zero_of_residue_eq_zero hp wed_100 v g c i hd x (fun i => by simp [show d i r = 0 from m i]) (by
      obtain ⟨z, w, rfl⟩ := i.1 r
      simpa [exists_integral_regular_representation wed_100, sub_eq_zero] using e z)⟩) fun q τ b _ u _ => derivation_eq_zero_of_pow_eq_self c.2 _ b u
  let J (y : S →+* V) : K →+* A := j.comp ((y.comp K.subtype).codRestrict W fun r => hW y r r.2)
  obtain ⟨m, f⟩ := mul_106 _ ((mk (I p A)).comp (J x)) (((mk _).comp ζ).comp K.subtype) (ad_sq_sub_two_i_smul_ad_eq_zero pm)
  have := Fact.mk hp
  have := (CharP.charP_iff_prime_eq_zero hp).2 (ad_sq_sub_two_i_smul_ad_eq_zero (pm (A := S)))
  obtain ⟨Φ, b, -⟩ := integral_of_weighted_coordinates g.1 (mk (I p S)) mk_surjective ((I p S).mk_ker.symm ▸ c.2) (ev fun i => ι (t i) ^ p ^ m)
    (((iterateFrobenius _ p m).comp (mk _)).comp ι) (int_polynomial_hom_ext (by simp [iterateFrobenius_def]))
  obtain ⟨Φ, rfl, -⟩ := exists_countable_compatible_extension c.1 i c.2 pm Φ
  replace b := DFunLike.congr_fun (ring_hom_ext_of_surjective_mod i.1 (IsHausdorff.bot _) (ad_sq_sub_two_i_smul_ad_eq_zero pm) (g := (mk _).comp Φ) (RingHom.ext b))
  refine ⟨x.comp Φ, fun r m => ⟨_, rfl, shifted_commutator_sandwich_eq_zero A (ζ.comp K.subtype) (J (x.comp Φ)) a.toIsHausdorff (fun q τ s u => fixed_points_equal_of_congruent a s
    (by rw [← map_pow, u]) (by rw [← map_pow, u]) ((f τ).trans ?_)) ⟨r, m⟩⟩⟩
  replace u : τ.1 ^ q = τ := congrArg Subtype.val u
  rw [← map_pow]
  exact congrArg ((mk _).comp j) (Subtype.ext (congrArg x (fixed_points_equal_of_congruent c.2 s (by rw [← map_pow, u]) (by rw [pow_right_comm, u]) (b τ)).symm))

end finite_scale_index.extended_lie_algebra.R
