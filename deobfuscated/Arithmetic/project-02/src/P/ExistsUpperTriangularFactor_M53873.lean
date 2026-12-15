import P.ModelLiftingPrinciples_M58238
import P.BoundOfDisjointPrimeSupports_M47916

noncomputable section
namespace w_arith.SmoothCurve_1.CyclicInvariantDivisor.discriminant_error_bound
open Polynomial IntermediateField KaehlerDifferential NumberField Height PolynomialLinearAlgebra_1

section
variable {k K : Type} [Field k] [Field K] [Algebra k K] {T g : K} {W : ValuationSubring K} {q : k[X]}

theorem valuation_lt_one_or_of_mul_1 (h : W.valuation (T * g) < 1) : W.valuation T < 1 ∨ W.valuation g < 1 := by
  by_contra! c
  exact h.not_ge (map_mul W.valuation T g ▸ one_le_mul c.1 c.2)

theorem exists_upper_triangular_factor (hW : Over k W) (h : T ∈ W) (hq : q ≠ 0) (l : W.valuation (aeval T q) < 1) :
    ∃ r, Irreducible r ∧ r ∣ q ∧ W.valuation (aeval T r) < 1 := by
  induction q using WfDvdMonoid.induction_on_irreducible with
  | zero => exact (hq rfl).elim
  | unit u hu =>
    obtain ⟨s, hs⟩ := hu.exists_left_inv
    have := valuation_mul_lt_one_of_lt_of_le_2 (aeval_mem_of_integral_coeffs hW h s) l
    rw [← map_mul, hs, map_one, map_one] at this
    exact this.false.elim
  | mul a i ha hi ih =>
    refine (valuation_lt_one_or_of_mul_1 (map_mul (aeval T) i a ▸ l)).elim (fun l => ⟨i, hi, dvd_mul_right _ _, l⟩) fun l => ?_
    obtain ⟨r, hr, d, l⟩ := ih ha l
    exact ⟨r, hr, d.mul_left _, l⟩

theorem valuation_sub_constant_mul_pow_lt_one (hW : Over k W) {a c : k} (h : W.valuation (g - algebraMap k K a) < 1)
    (h' : W.valuation (T - algebraMap k K c) < 1) (m : ℕ) :
    W.valuation (g * T ^ m - algebraMap k K (a * c ^ m)) < 1 := by
  induction m with
  | zero => simpa using h
  | succ m ih =>
    convert W.valuation.map_add_lt (valuation_mul_lt_one_of_lt_of_le_2 (mem_of_sub_scalar_valuation_lt_one hW h') ih) (valuation_mul_lt_one_of_lt_of_le_2 (hW (a * c ^ m)) h') using 2
    simp only [map_mul, map_pow]; ring

theorem differential_factorization_obstruction (hg : k⟮T⟯ = ⊤) (hW : Over k W) {m : ℕ} (hm : 0 < m) {c d : K}
    (inj : Function.Injective fun s : K => s • exists_joint_modular_model k m (D k K T)) (l : W.valuation g < 1) (hc : c ∈ W) (e : T = g * c)
    (exists_valuation_witnesses : D k K g = d • D k K T) : ¬ W.valuation d < 1 := fun ld => by
  obtain ⟨d', hd', h_loc_8633⟩ := singular_chart_discriminant_criterion hg hW (e ▸ mul_mem ((W.valuation_le_one_iff _).1 l.le) hc) hc
  have h : D k K T = (d' * g + c * d) • D k K T := by
    conv_lhs => rw [e, Derivation.leibniz, exists_valuation_witnesses, h_loc_8633, smul_smul, smul_smul, ← add_smul, mul_comm g]
  have h2 : (d' * g + c * d) ^ m = 1 := inj (by dsimp only; rw [← tensor_power_smul, ← h, one_smul])
  have := pow_lt_one' (W.valuation.map_add_lt (valuation_mul_lt_one_of_lt_of_le_2 hd' l) (valuation_mul_lt_one_of_lt_of_le_2 hc ld)) hm.ne'
  rw [← map_pow, h2, map_one] at this
  exact this.false

theorem constant_coeff_of_valuation_lt_one (hW : Over k W) (l : W.valuation T < 1) {n N : ℕ} {β : Fin n → k} {a : k}
    (e : g * aeval T (den β ^ N) = aeval T q) (h : W.valuation (g - algebraMap k K a) < 1) : q.coeff 0 = a := by
  have := hom_103 (a := 0) (q := q - den β ^ N * C a) hW (by simpa using l) (by
    rw [map_sub, map_mul, ← e, aeval_C, mul_comm, ← mul_sub]
    exact valuation_mul_lt_one_of_lt_of_le_2 (aeval_mem_of_integral_coeffs hW ((W.valuation_le_one_iff _).1 l.le) _) h)
  simpa [den, eval_prod, sub_eq_zero, coeff_zero_eq_eval_zero] using this

theorem adjoin_eq_top_of_consecutive_orders (h : k⟮g⟯ = ⊤) {S : IntermediateField k K} (m : g ∈ S) : S = ⊤ :=
  eq_top_iff.2 (h ▸ adjoin_simple_le_iff.2 m)

end

variable (b : witt_homogeneous_certificate.ValuationChainHypotheses) {F : Type} [Field F]
include b

theorem exists_curve_valuation_equiv (C : SmoothCurve_1 F) : ∃ e : C.X ≃ {W : ValuationSubring C.field // Over F W},
    (∀ y f, f ∈ (e y).1 ↔ f ∈ localRing_1 y) ∧ (∀ y f, regular_at_point y f ↔ (e y).1.valuation f < 1) ∧
    (∀ x : C.FieldValuedPoint, (e x.exists_balanced_affine_rescaling).1 ∈ exists_finsupp_finite_place_exponents F C.field) ∧ Function.Injective (FieldValuedPoint.exists_balanced_affine_rescaling (C := C)) ∧
      ∀ (y : C.X), ∀ u ∉ localRing_1 y, Transcendental F u := by
  obtain ⟨-, e, he⟩ := b.dedekind_domain_data_1 F C
  obtain ⟨e', lie_bracket_eq_zero_of_ne⟩ := b.adapted_family_of_theta_relations F C
  have h (x : C.FieldValuedPoint) : (e x.exists_balanced_affine_rescaling).1 = e' x := ValuationSubring.toSubring_injective ((he _).1.trans (lie_bracket_eq_zero_of_ne x).symm)
  refine ⟨e, fun y f => (he y).1 ▸ Iff.rfl, fun y => (b.frobenius_lift_approximation F C y _ (he y).1).1, fun x => h x ▸ (e' x).2,
    fun x x' c => e'.injective (Subtype.ext (by rw [← h, ← h, c])), fun y u hu a => hu ?_⟩
  obtain ⟨c, rfl⟩ := b.field_algebra_condition_3 F C u a
  exact (he y).1 ▸ (e y).2 c

theorem mem_exceptional_set_of_regular_aeval {P : Pair F} {u : P.C.field} {f : F[X]} (h : P.monic_regularity_divisor_and_generator u f) {z : P.C.X}
    (l : regular_at_point z (aeval u f)) : z ∈ P.Δ := by
  obtain ⟨e, -, wed_100, -⟩ := exists_curve_valuation_equiv b P.C
  obtain ⟨hg, -, m, hf⟩ := h
  simp only [wed_100] at hf l
  have hz := monic_root_mem_valuation_ring (e z).2 m l
  obtain ⟨r, hr, ⟨s, hs⟩, mul_mem_both⟩ := exists_upper_triangular_factor (e z).2 hz m.ne_zero l
  have : ¬ f ∣ s := fun d => hr.not_isUnit (isUnit_of_dvd_one ((mul_dvd_mul_iff_right
    (right_ne_zero_of_mul (hs ▸ m.ne_zero))).1 (by rwa [← hs, one_mul])))
  simp only [hf, not_forall] at this
  obtain ⟨y, hy, ly⟩ := this
  have affine_lie_morphism_of_torsion_fixed := (hf f).1 dvd_rfl y hy
  have hu := monic_root_mem_valuation_ring (e y).2 m affine_lie_morphism_of_torsion_fixed
  replace affine_lie_morphism_of_torsion_fixed := (valuation_lt_one_or_of_mul_1 (by rwa [hs, map_mul] at affine_lie_morphism_of_torsion_fixed)).resolve_right ly
  exact e.injective (Subtype.ext (le_antisymm (le_of_common_irreducible hg (e y).2 hu (e z).2 hz hr affine_lie_morphism_of_torsion_fixed mul_mem_both)
    (le_of_common_irreducible hg (e z).2 hz (e y).2 hu hr mul_mem_both affine_lie_morphism_of_torsion_fixed))) ▸ hy

theorem distinct_coordinate_value_estimate (M : DifferentialExactness.exists_valued_linear_form_bounds) [NumberField F] {C : SmoothCurve_1 F} {x : C.FieldValuedPoint} {n m : ℕ} {y : Fin n → C.X}
    {U : C.field} {α : Fin n → F} {i j : Fin n} (hα : α j ≠ α i) (hm : 0 < m) (hU : F⟮U⟯ = ⊤)
    (hx : U ∉ localRing_1 x.exists_balanced_affine_rescaling) (hy : ∀ l, regular_at_point (y l) (U - algebraMap F _ (α l))) :
    point_height_condition x (Set.range y) m (m * vector_height α) := by
  obtain ⟨e, he, wed_100, hp, -, ht⟩ := exists_curve_valuation_equiv b C
  intro t s a s' a' par hs hs' fin
  have hW := (e x.exists_balanced_affine_rescaling).2
  have h0 : U - algebraMap F _ (α i) ∉ (e x.exists_balanced_affine_rescaling).1 := fun c => hx ((he _ _).1 (by simpa using add_mem c (hW (α i))))
  have h1 : U - algebraMap F _ (α i) ≠ 0 := fun c => h0 (c ▸ zero_mem _)
  have h_le_7708 := valuation_inv_lt_inv_iff h0
  have hT : Transcendental F (U - algebraMap F _ (α i))⁻¹ := fun c =>
    ht _ _ (mt (he _ _).2 h0) (IsAlgebraic.inv_iff.1 c)
  have hg : F⟮(U - algebraMap F _ (α i))⁻¹⟯ = ⊤ := adjoin_eq_top_of_consecutive_orders hU (by
    simpa using add_mem (inv_mem (mem_adjoin_simple_self F (U - algebraMap F _ (α i))⁻¹))
      (_root_.algebraMap_mem _ (α i)))
  have hβ (l) : aeval (U - algebraMap F _ (α i))⁻¹ (1 - .C (α l - α i) * .X : F[X]) =
      (U - algebraMap F _ (α i))⁻¹ * (U - algebraMap F _ (α l)) := by
    simp only [map_sub, map_one, map_mul, aeval_C, aeval_X]; field_simp; ring
  generalize (U - algebraMap F _ (α i))⁻¹ = T at h_le_7708 hT hg hβ
  have affine_combination_mem_target := (ValuationSubring.valuation_le_one_iff _ _).1 h_le_7708.le
  obtain ⟨inj, mass⟩ := (b.sharp_mordell_conjecture_holds_1 F C m).2 T hT
  have lt := (wed_100 _ _).1 ((par t).2 ⟨1, one_mem _, (mul_one t).symm⟩)
  obtain ⟨d, hd, exists_valuation_witnesses⟩ := singular_chart_discriminant_criterion hg hW affine_combination_mem_target ((ValuationSubring.valuation_le_one_iff _ _).1 lt.le)
  obtain ⟨ε, hε⟩ := (hp x).2 d hd
  have ε0 : ε ≠ 0 := by
    rintro rfl
    obtain ⟨c, hc, aeval_tower_eq_eval_map⟩ := (par T).1 ((wed_100 _ _).2 h_le_7708)
    exact differential_factorization_obstruction hg hW hm inj.1 lt ((he _ _).2 hc) aeval_tower_eq_eval_map exists_valuation_witnesses (by simpa using hε)
  have eq (s : C.field) : s • exists_joint_modular_model F m (D F _ t) = (s * d ^ m) • exists_joint_modular_model F m (D F _ T) := by
    rw [exists_valuation_witnesses, tensor_power_smul, mul_smul]
  have key {s a} (h : Wei_100 x (Set.range y) m t s a) : ∃ (p : F[X]) (N : ℕ),
      s * d ^ m * aeval T (den (fun l => α l - α i) ^ N) = aeval T p ∧ p.coeff 0 = a * ε ^ m := by
    obtain ⟨p, N, f670928⟩ := exists_unit_factorization_at_simple_root (g := s * d ^ m) (q := den fun l => α l - α i) hT hg fun W hW mem_sup_multiples_iff => by
      obtain ⟨z, hz⟩ := e.surjective ⟨W, hW⟩
      obtain rfl : (e z).1 = W := congrArg _ hz
      by_cases c : z ∈ Set.range y
      · obtain ⟨l, rfl⟩ := c
        rw [den, ← Finset.prod_erase_mul _ _ (Finset.mem_univ l), map_mul, hβ]
        exact .inr (valuation_mul_lt_one_of_lt_of_le_2 (aeval_mem_of_integral_coeffs hW mem_sup_multiples_iff _) (valuation_mul_lt_one_of_lt_of_le_2 mem_sup_multiples_iff ((wed_100 _ _).1 (hy l))))
      · have := (Submodule.mem_iInf _).1 ((Submodule.mem_iInf _).1 h.1 z) c
        obtain ⟨c, hc, aeval_tower_eq_eval_map⟩ := exists_gram_form_of_smooth_coordinates hg hW mem_sup_multiples_iff
          (by rwa [show ((e z).1 : Set C.field) = localRing_1 z from Set.ext (he z)])
        exact .inl (inj.1 ((eq s).symm.trans aeval_tower_eq_eval_map) ▸ hc)
    exact ⟨p, N, f670928, constant_coeff_of_valuation_lt_one hW h_le_7708 f670928 (valuation_sub_constant_mul_pow_lt_one hW ((wed_100 _ _).1 h.2.1) hε m)⟩
  refine (bound_of_disjoint_prime_supports (x := fun p : Fin n × Fin n => ε⁻¹ * (α p.1 - α p.2))
    (fun c => mul_ne_zero (inv_ne_zero ε0) (sub_ne_zero.2 hα) (congrFun c (j, i)))
    (fun v => ⟨(hs v).1.2.2, valuation_le_scaled_diameter_pow hα ε0 v.1 fun R hR le => ?_⟩)
    (fun v => ⟨(hs' v).1.2.2, valuation_le_scaled_diameter_pow hα ε0 v.1 fun R hR le => ?_⟩) fin).trans_eq
    (congrArg _ (logHeight_smul_eq_logHeight _ (inv_ne_zero ε0)))
  · obtain ⟨p, N, f670928, e0⟩ := key (hs v).1
    rw [← e0]
    refine (v.norm_embedding_eq _).symm.trans_le (embedding_pair_size_bound M hT hg v.embedding hm hR
      (fun l => (v.norm_embedding_eq _).trans_le (le l)) f670928 ?_)
    rw [← b.number_field_condition_8, mass _ _ _ _ hm (eq _).symm]
    exact (hs v).2 _ v.mk_embedding
  · obtain ⟨p, N, f670928, e0⟩ := key (hs' v).1
    rw [← e0]
    exact local_matrix_norm_bound hT hg v.add_le hR le f670928 inj.1 (by rw [← eq]; exact (hs' v).2)

end w_arith.SmoothCurve_1.CyclicInvariantDivisor.discriminant_error_bound
