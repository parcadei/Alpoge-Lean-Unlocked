import P.SubspaceDivisorData_M90134
import P.SumBilinearColumnsMulTranspose_M42433

set_option autoImplicit false
noncomputable section
namespace finite_scale_index.extended_lie_algebra.AnalyticCoordinates_3
open Matrix MvPolynomial NumberField finite_scale_index.integral_matrix_polynomial_bound Subring LocalEvaluationField exists_large_orbit_image_subset
variable {D : IsHypersurfacePresentation} {C : D.LevelIndexedCoordinateFamily} {s : ValuativeRankOneBounds} {K : BoundedLieFiltration} {W : LocalEvaluationField D C s K} {p : ℕ} {v : PadicComplexValuation p} {j j' : Fin W.n} {𝓗 : Set (transform_compatible D.n ℚ)}
  {l N e : ℕ} {H : multivariate_polynomial_analytic_hypothesis.WeightedLieBasis s.N l} (A : W.LocalArithmeticCompatibility H N) {R R' U : Type} [CommRing R] [CommRing R'] [CommRing U]

def integer_component_hom (j : Fin W.n) : 𝓞 K →+* W.S j := W.κ.codRestrict _ A.residue_mem_subring
def complexity_functional_splitting (j : Fin W.n) (l : Fin (C.r 3)) : W.S j := ⟨_, A.indexed_value_mem l⟩
theorem splitting_apply_index : complexity_functional_splitting A j (W.i j) = 1 := Subtype.ext (div_self (A.ne_zero_of_order_eq_one j))
theorem perfect_field_interpolant : ∃ b, b * eval₂ (integer_component_hom A j) (complexity_functional_splitting A j) (W.U j) = 1 ∧ b.1 = (W.h (W.i j) j 1)⁻¹ := ⟨⟨_, (A.generated_subring_le_iff.1 le_rfl).2.2⟩, Subtype.ext
  ((congrArg (_ * ·) (eval₂_comp_left (W.S j).subtype (integer_component_hom A j) (complexity_functional_splitting A j) _)).trans (inv_mul_cancel₀ (A.gen j).2.1)), rfl⟩
theorem mem_of_components_and_splitting {T : Subring (W.S j)} (i : ∀ a b, a * b = 1 → b ∈ T → a ∈ T) (k : ∀ a, integer_component_hom A j a ∈ T) (f : ∀ l, complexity_functional_splitting A j l ∈ T) (a) : a ∈ T := by
  obtain ⟨b, u, w⟩ := perfect_field_interpolant (j := j) A
  obtain ⟨_, m, e⟩ := (A.generated_subring_le_iff (S := T.map (W.S j).subtype)).2 ⟨⟨fun a => ⟨_, k a, rfl⟩, fun l => ⟨_, f l, rfl⟩⟩,
    ⟨_, i ⟨_, (A.generated_subring_le_iff.1 le_rfl).2.1⟩ N (Subtype.ext (inv_mul_cancel₀ (Nat.cast_ne_zero.2 A.fin.2.2.1.ne'))) (natCast_mem T N), rfl⟩,
    _, i _ _ u (eval₂_mem (fun _ _ => k _) f), w⟩ a.2
  exact Subtype.ext e ▸ m
theorem ext_of_eq_on_splitting {μ ν : W.S j →+* R} (k : ∀ a, μ (integer_component_hom A j a) = ν (integer_component_hom A j a)) (f : ∀ l, μ (complexity_functional_splitting A j l) = ν (complexity_functional_splitting A j l)) : μ = ν :=
  RingHom.ext (mem_of_components_and_splitting A (T := μ.eqLocus ν) (fun a b u (w : _ = _) => left_inv_eq_right_inv (a := μ b) (by rw [← map_mul, u, map_one])
    (by rw [w, ← map_mul, mul_comm, u, map_one])) k f)
theorem mem_of_sup_generators_mem {F : Type} [Field F] {S S' : Subring F} {T : Subring ↥(S ⊔ S')} (h : ∀ a, inclusion le_sup_left a ∈ T)
    (h' : ∀ a, inclusion le_sup_right a ∈ T) (a) : a ∈ T :=
  let ⟨_, m, e⟩ := sup_le (c := T.map (S ⊔ S').subtype) (fun b u => ⟨_, h ⟨b, u⟩, rfl⟩) (fun b u => ⟨_, h' ⟨b, u⟩, rfl⟩) a.2
  Subtype.ext e ▸ m
theorem is_algebraic_of_specializations {S : Subring W.F} {a : S} {O} (m : a.1 ∈ algebraic_relation_of_cofinite_specializations W.F O) : IsAlgebraic ℤ a :=
  (isAlgebraic_algHom_iff S.subtype.toIntAlgHom S.subtype_injective).1 (algebraic_of_cofinite_specializations m)

variable {Q : Subring (𝓗 → W.F)} {μ : ↥(W.S j ⊔ algebraic_relation_of_cofinite_specializations W.F (complex_valuation_subring v)) →+* Q} {G : Fin (C.r 3) → Q}
variable (μ G j') in
structure DifferentialLieCompatibility {T : Type} [CommRing T] (lam : Q →+* T) (φ' : W.S j' →+* T) (d : Fin s.m → Derivation ℤ T T) (c : transform_compatible s.N T) : Prop where
  mor : (W.P j).DifferentialLieComparison (lam.comp (μ.comp (inclusion le_sup_left))) (W.P j') φ' d c
  aev_100 : ∀ (R : Type) [CommRing R] (β : T →+* R) δ, residue_derivation_compatible β δ → (∀ b, δ (lam (μ (inclusion le_sup_left ((W.P j).t b)))) = 0) → ∀ r, δ r = 0
  ev : ∀ y β (z : T →+* ℂ) a b w, (∀ q : Q, W.IntegralMatrixHypotheses y (q.1 β) (z (lam q))) → W.IntegralMatrixHypotheses y (W.c j j' β a b) w → z (c a b) = w
  ext : ∀ (R' : Type) [CommRing R'] (η : Q →+* R') (η' : W.S j' →+* R'), ∃ m : transform_compatible s.N R', ∀ (R : Type) [CommRing R] (Λ : R' →+* R),
    (∀ l, Λ (η (G l)) = Λ (η (G (W.i j'))) * Λ (η' (complexity_functional_splitting A j' l))) → (∀ a, Λ (η (μ (inclusion le_sup_left (integer_component_hom A j a)))) = Λ (η' (integer_component_hom A j' a))) →
      ∃ β : T →+* R, β.comp lam = Λ.comp η ∧ β.comp φ' = Λ.comp η' ∧ c.map β = m.map Λ
theorem complementary_factors_mul_eq_eval (t : Stab v C e 𝓗) (T : ConstantSectionPresentation Q μ G) (β : 𝓗) (l) : (G l).1 β = (G (W.i j')).1 β * W.π β (complexity_functional_splitting A j' l) := by
  have := A.pullback_weight_ne_zero (t _ β.2).1 (A.ne_zero_of_order_eq_one j')
  rw [T.g, T.g]; exact ((congrArg _ (A.pullback_ratio (t _ β.2).1 _ l)).trans (by field_simp)).symm
theorem exists_ring_realization_of_stabilizer (t : Stab v C e 𝓗) (T : ConstantSectionPresentation Q μ G) : ∃ (T : Type) (_ : CommRing T) (lam : Q →+* T), ∃ φ' d c, DifferentialLieCompatibility j' A μ G lam φ' d c := by
  obtain ⟨m, hc, hp⟩ := T.h j'
  have u : IsUnit fun β : 𝓗 => W.h (W.i j) j' β := Pi.isUnit_iff.2 fun β => (A.det_pair_ne_zero (t _ β.2).1 (A.ne_zero_of_order_eq_one j)).isUnit
  have u' : IsUnit (inclusion (le_inverse_projector_bound m) ⟨_, m⟩) := let ⟨g, k⟩ := u.exists_right_inv; .of_mul_eq_one ⟨g, 1, by simp [k]⟩ (Subtype.ext k)
  have st : ∀ b, ∀ q ∈ weighted_projectors_mul_inverse m, (fun β => W.d j b (q β)) ∈ weighted_projectors_mul_inverse m := fun b q ⟨n, k⟩ => ⟨n + n, by
    convert sub_mem (mul_mem (pow_mem m n) (T.d b _ k)) (mul_mem (T.d b _ (pow_mem m n)) k) using 1
    ext β; simp only [Pi.mul_apply, Pi.sub_apply, Derivation.leibniz, smul_eq_mul, pow_add]; ring⟩
  let φ' : W.S j' →+* weighted_projectors_mul_inverse m := (Pi.ringHom fun β : 𝓗 => (W.π β : W.F →+* W.F).comp (W.S j').subtype).codRestrict _ fun a => hp a a.2
  let d : Fin s.m → Derivation ℤ (weighted_projectors_mul_inverse m) (weighted_projectors_mul_inverse m) := fun b => .mk' (AddMonoidHom.mk' (fun q => ⟨_, st b q.1 q.2⟩) fun _ _ =>
    Subtype.ext (_root_.funext fun β => map_add (W.d j b) _ _)).toIntLinearMap fun _ _ => Subtype.ext (_root_.funext fun β => (W.d j b).leibniz _ _)
  let pr : 𝓗 → weighted_projectors_mul_inverse m →+* W.F := fun β => (Pi.evalRingHom _ β).comp (weighted_projectors_mul_inverse m).subtype
  have i : ∀ a b, (∀ β, pr β a = pr β b) → a = b := fun a b h => Subtype.ext (_root_.funext h)
  have exists_uniform_valuation_bound_of_is_algebraic : ∀ r : weighted_projectors_mul_inverse m, ∃ (n : ℕ) (q : Q), inclusion (le_inverse_projector_bound m) ⟨_, m⟩ ^ n * r = inclusion (le_inverse_projector_bound m) q := fun ⟨r, n, k⟩ => ⟨n, ⟨_, k⟩, rfl⟩
  refine ⟨weighted_projectors_mul_inverse m, _, inclusion (le_inverse_projector_bound m), φ', d, of fun a b => ⟨_, (hc a b).1⟩, derivation_descent_of_joint_injectivity pr i (fun _ _ _ => rfl) (.of_mul_eq_one
    (of fun a b => ⟨_, (hc a b).2⟩) (Matrix.ext fun a b => i _ _ fun β => (RingHom.map_matrix_mul _ _ a b (pr β)).trans (congrFun₂
      ((mul_nonsing_inv _ ((isUnit_iff_isUnit_det _).1 (A.hk j j' _ _ (t _ β.2).1).1.lie.1)).trans (map_one (pr β).mapMatrix).symm) a b)))
    fun β => ?_, fun R _ β δ k z r => ?_, fun y β z a b w h k => ?_, fun R' _ η η' => ?_⟩
  · rw [show (pr β).comp _ = (W.S j).subtype from RingHom.ext fun a => T.mu _ β]; exact (A.hk j j' _ _ (t _ β.2).1).1
  · have shifted_commutator_sandwich_eq_zero := residue_derivation_comp k (inclusion (le_inverse_projector_bound m))
    have mul_106 := residue_derivation_comp shifted_commutator_sandwich_eq_zero μ
    have map_zeta_ratio_inv_action := exists_binomial_sum_coefficients T.exists_unique_adic_variable_lift.1 shifted_commutator_sandwich_eq_zero (mem_of_sup_generators_mem (T := exists_bounded_integer_kernel_generators mul_106) (value_direct_sum_ge_log_card (A.exists_unique_adic_variable_lift j).1 (residue_derivation_comp mul_106 _) z) fun a =>
      derivation_eq_zero_of_algebraic_int (F := killing_pairing_ne_zero W v) (residue_derivation_comp mul_106 (inclusion le_sup_right)) (is_algebraic_of_specializations (S := algebraic_relation_of_cofinite_specializations _ _) a.2))
    obtain ⟨n, q, o⟩ := exists_uniform_valuation_bound_of_is_algebraic r
    have := (k.2 _ r).symm.trans ((congrArg δ o).trans (map_zeta_ratio_inv_action q))
    rw [show δ _ = 0 from (exists_bounded_integer_kernel_generators k).pow_mem (map_zeta_ratio_inv_action ⟨_, m⟩) n, zero_mul, add_zero] at this
    exact ((u'.pow n).map β).mul_right_eq_zero.1 this
  · obtain ⟨n, q, o⟩ := exists_uniform_valuation_bound_of_is_algebraic ⟨_, (hc a b).1⟩
    refine ((u'.map z).pow n).mul_left_cancel (((congrArg (· * _) (map_pow z _ n)).symm.trans (map_mul z _ _).symm).trans ?_)
    exact (congrArg z o).trans ((h q).lift_unique_of_jacobian ((congrArg (W.IntegralMatrixHypotheses y · _) (congrArg (pr β) o)).mp (((h ⟨_, m⟩).pow n).mul k)))
  obtain ⟨a, ha⟩ := Ideal.mem_span_range_iff_exists_fun.1 (T.sp.ge trivial : (1 : Q) ∈ _)
  obtain ⟨k, sc⟩ := A.scalar_of_preserves_annihilator j'
  obtain ⟨b, hb, -⟩ := perfect_field_interpolant (j := j') A
  choose n q o using fun a b => exists_uniform_valuation_bound_of_is_algebraic ⟨_, (hc a b).1⟩
  refine ⟨of fun x y => ((∑ l, η (a l) * η' (complexity_functional_splitting A j' l)) ^ k * η' b) ^ n x y * η (q x y), fun R _ Λ h h' => ?_⟩
  have g1 : Λ (η (G (W.i j'))) * Λ (∑ l, η (a l) * η' (complexity_functional_splitting A j' l)) = 1 := by
    rw [← map_one Λ, ← map_one η, ← ha]
    simp only [map_sum, map_mul, Finset.mul_sum]
    exact Finset.sum_congr rfl fun l _ => by rw [h l]; ring
  have g2 : Λ ((∑ l, η (a l) * η' (complexity_functional_splitting A j' l)) ^ k * η' b) * Λ.comp η ⟨_, m⟩ = 1 := by
    rw [show (⟨_, m⟩ : Q) = eval₂ ((μ.comp (inclusion le_sup_left)).comp (integer_component_hom A j)) G (W.U j') from Subtype.ext (_root_.funext fun β =>
      ((eval₂_comp_left ((Pi.evalRingHom _ β).comp Q.subtype) _ _ _).trans (congrArg₂ (eval₂ · · _) (RingHom.ext fun a => T.mu _ β)
        (_root_.funext (T.g · β)))).symm), eval₂_comp_left, show (Λ.comp η).comp _ = (Λ.comp η').comp (integer_component_hom A j') from RingHom.ext h',
      show Λ.comp η ∘ G = _ from _root_.funext h, sc, show eval₂ _ (fun x => Λ (η' (complexity_functional_splitting A j' x))) _ = _ from
        (eval₂_comp_left (Λ.comp η') _ (complexity_functional_splitting A j') _).symm, map_mul, map_pow,
      mul_mul_mul_comm, ← mul_pow, mul_comm (Λ _), g1, one_pow, one_mul]
    exact (map_mul (Λ.comp η') _ _).symm.trans ((congrArg _ hb).trans (map_one _))
  obtain ⟨β, f⟩ := exists_ring_hom_extending m u (Λ.comp η) (.of_mul_eq_one_right _ g2)
  have f' := RingHom.congr_fun f
  refine ⟨β, f, ext_of_eq_on_splitting A (fun a => (congrArg β (i _ _ fun β => (A.projection_fixes_integers a).trans (T.mu (inclusion le_sup_left (integer_component_hom A j a)) β).symm)).trans ((f' _).trans (h' a)))
    fun l => (IsUnit.of_mul_eq_one _ g1).mul_left_cancel ?_, Matrix.ext fun x y => ?_⟩
  · exact ((congrArg (· * _) (f' _)).symm.trans ((map_mul β _ _).symm.trans (congrArg β (i _ _ fun β => (complementary_factors_mul_eq_eval A t T β l).symm)))).trans
      ((f' _).trans (h l))
  have := (congrArg β (o x y)).trans (f' _)
  rw [map_mul, map_pow, show β _ = _ from f' _] at this
  rw [map_apply, map_apply, of_apply, of_apply, map_mul, map_pow, show Λ (η _) = _ from this.symm, ← mul_assoc, ← mul_pow, g2, one_pow, one_mul]

end finite_scale_index.extended_lie_algebra.AnalyticCoordinates_3
