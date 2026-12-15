import P.AevalPderivPolynomialAeval_M99138
import P.CompatibleTorsionAction_M24247
import P.ComplexStructureFactorIdentities_M88544

set_option autoImplicit false
noncomputable section
namespace finite_scale_index.H.polynomial_ideal_degree_condition
open Polynomial SiegelGeometry.scalar_extension_condition_1 finite_scale_index.N
variable {K L R : Type} [Field K] [Field L] [CommRing R] {j : R →+* L} {π : R} {O : ValuationSubring L}

theorem mab_100 {a b : L} (h : O.valuation (a - b) < 1) (hb : b ∈ O) : a ∈ O :=
  sub_add_cancel a b ▸ add_mem (O.mem_of_valuation_le_one _ h.le) hb
theorem valuation_aeval_le_pow {a : L} (h : a ∈ O) : O.valuation a ≤ 1 := (O.valuation_le_one_iff _).2 h
theorem range_uncurry_const_singleton {a : L} (h : a ∈ O) (h' : a⁻¹ ∈ O) (a0 : a ≠ 0) : O.valuation a = 1 :=
  (valuation_aeval_le_pow h).eq_or_lt.resolve_right fun l => (O.mem_nonunits_iff_or.1 (O.mem_nonunits_iff.2 l)).elim a0 (· h')
theorem exists_compatible_inverse_of_unit_constant {g : L ≃+* L} (a : ∀ b ∈ O, O.valuation (g b - b) < 1) (c : L) (hb : g c ∈ O) : c ∈ O := by_contra fun n => by
  have l : O.valuation c⁻¹ < 1 := O.mem_nonunits_iff.1 (O.mem_nonunits_iff_or.2 (.inr (by rwa [inv_inv])))
  have := O.valuation.map_add_lt (a _ (O.mem_of_valuation_le_one _ l.le)) l
  rw [sub_add_cancel, map_inv₀ g, ← O.mem_nonunits_iff, O.mem_nonunits_iff_or, inv_inv, inv_eq_zero, g.map_eq_zero_iff] at this
  exact this.elim (fun e => n (e ▸ zero_mem O)) (· hb)

def CompatibleRingLift (O : ValuationSubring L) : Subgroup (L ≃+* L) where
  carrier := {g | ∀ b ∈ O, O.valuation (g b - b) < 1}
  one_mem' b _ := show O.valuation (b - b) < 1 by rw [sub_self, map_zero]; exact zero_lt_one
  mul_mem' {g h} a c b hb := by
    have := O.valuation.map_add_lt (a (h b) (mab_100 (c b hb) hb)) (c b hb)
    rwa [sub_add_sub_cancel] at this
  inv_mem' {g} a b hb := by
    obtain ⟨c, rfl⟩ := g.surjective b
    rw [O.valuation.map_sub_swap, show g⁻¹ (g c) = c from g.symm_apply_apply c]
    exact a c (exists_compatible_inverse_of_unit_constant a c hb)

theorem fixed_of_pow_fixed_near_one {g : L ≃+* L} {u : L} (h : g u = u) (i : ℕ) : (g ^ i) u = u := by
  induction i with
  | zero => rw [pow_zero]; rfl
  | succ i ih => rw [pow_succ]; exact (congrArg (g ^ i) h).trans ih
theorem eve_101 {g : L ≃+* L} {b : L} (s : Finset L) (h : ∀ i, (g ^ i) b ∈ s) {d : ℕ} (hd : s.card ≤ d) :
    (g ^ d.factorial) b = b := by
  have key : ∀ a c, a < c → c ∈ Finset.range (d + 1) → (g ^ a) b = (g ^ c) b → (g ^ d.factorial) b = b := fun a c l hc e => by
    obtain ⟨r, rfl⟩ := Nat.exists_eq_add_of_lt l
    obtain ⟨q, hq⟩ := Nat.dvd_factorial r.succ_pos (show r + 1 ≤ d by have := Finset.mem_range.1 hc; omega)
    rw [add_assoc, pow_add] at e
    rw [hq, pow_mul]
    exact fixed_of_pow_fixed_near_one ((g ^ a).injective e).symm q
  obtain ⟨a, ha, c, hc, ne, e⟩ := Finset.exists_ne_map_eq_of_card_lt_of_maps_to (s := Finset.range (d + 1)) (t := s)
    (by rw [Finset.card_range]; omega) (f := fun i => (g ^ i) b) fun i _ => h i
  exact ne.lt_or_gt.elim (key a c · hc e) (key c a · ha e.symm)

theorem eq_of_coefficient_map_eq (hn : ∀ n : ℕ, n ≠ 0 → O.valuation n = 1) {g : L ≃+* L} (hg : g ∈ CompatibleRingLift O) {b u : L} (hu : g u = u) {r : ℕ}
    (tendsto_inv_pow_at_top_zero : r ≠ 0) (hr : (g ^ r) b = b) (e : O.valuation (g b - b) = O.valuation u) : g b = b := by
  by_contra ne
  have u0 : O.valuation u ≠ 0 := e ▸ O.valuation.ne_zero_iff.2 (sub_ne_zero.2 ne)
  have c1 : O.valuation ((g b - b) / u) = 1 := by rw [map_div₀, e, div_self u0]
  have := O.valuation.map_sum_lt (s := Finset.range r) one_ne_zero fun i _ =>
    pow_mem hg i _ (O.mem_of_valuation_le_one _ c1.le)
  rw [Finset.sum_sub_distrib, Finset.sum_congr rfl fun i _ => show (g ^ i) ((g b - b) / u) = ((g ^ (i + 1)) b - (g ^ i) b) / u by
      rw [map_div₀, map_sub, fixed_of_pow_fixed_near_one hu, pow_succ]; rfl, ← Finset.sum_div, Finset.sum_range_sub fun i => (g ^ i) b, hr,
    show (g ^ 0) b = b by rw [pow_zero]; rfl, sub_self, zero_div, zero_sub, O.valuation.map_neg, Finset.sum_const,
    Finset.card_range, nsmul_eq_mul, map_mul, hn r tendsto_inv_pow_at_top_zero, c1, mul_one] at this
  exact this.false

theorem exists_div_of_mem_closure {b : L} (h : b ∈ Subfield.closure (Set.range j)) : ∃ x y, j x / j y = b := by
  rw [Subfield.mem_closure_iff, ← RingHom.coe_range, Subring.closure_eq] at h
  obtain ⟨_, ⟨x, rfl⟩, _, ⟨y, rfl⟩, e⟩ := h
  exact ⟨x, y, e⟩
theorem is_fraction_field_closure_range (hj : Function.Injective j) : IsFractionFieldImage (Subfield.closure (Set.range j)) j := by
  refine ⟨hj, fun x => ⟨⟨_, Subfield.subset_closure ⟨x, rfl⟩⟩, rfl⟩, fun b => ?_⟩
  obtain ⟨x, y, e⟩ := exists_div_of_mem_closure b.2
  by_cases hy : y = 0
  · refine ⟨0, 1, fun e => one_ne_zero (α := L) (by rw [← map_one j, e, map_zero]), ?_⟩
    change (b : L) * _ = _
    simp [← e, hy]
  · refine ⟨x, y, hy, ?_⟩
    change (b : L) * _ = _
    rw [← e, div_mul_cancel₀ _ fun e' => hy (hj (e'.trans (map_zero j).symm))]

theorem automorphism_mem_ring_stabilizer [Algebra K L] [IsDomain R] [Algebra.IsAlgebraic K L] [UniqueFactorizationMonoid R] (hF : IsFractionFieldImage K j) (hπ : Prime π)
    (h : Over j π O) {g : L ≃+* L} (i : GeneratedFunctionAlgebra j O g) : g ∈ CompatibleRingLift O := fun _ hb =>
  GeneratedFunctionAlgebra.lo (fun x => (h x).1) (g := (g : L →+* L)) i (let ⟨_, q⟩ := exists_column_choice_for_det_product hF hπ h hb; ⟨_, q⟩)

variable [CharZero L] {σ : Type} {T : σ → L}

theorem mem_subfield_of_generators {S : Subfield L} (h : ∀ i, T i ∈ S) {a : L} (ha : a ∈ matrix_submodule T) : a ∈ S :=
  (IntermediateField.adjoin_le_iff (T := S.toIntermediateField fun q => SubfieldClass.ratCast_mem _ q)).2
    (Set.range_subset_iff.2 h) ha
theorem is_algebraic_of_field_inclusion (hT : IsTranscendenceBasis ℚ T) {S : Subfield L} (h : ∀ i, T i ∈ S) : Algebra.IsAlgebraic S L :=
  have := hT.isAlgebraic_field
  ⟨fun a => IsIntegral.isAlgebraic ((is_integral_adjoin_iff_monic_eval_eq_zero (algebraMap S L)).2 fun O hO =>
    (is_integral_adjoin_iff_monic_eval_eq_zero (algebraMap (matrix_submodule T) L)).1 (Algebra.IsIntegral.isIntegral (R := matrix_submodule T) a) O fun x => hO ⟨_, mem_subfield_of_generators h x.2⟩)⟩
def algebraic_number_action_1 (g : L ≃+* L) (h : ∀ i, g (T i) = T i) : L ≃ₐ[matrix_submodule T] L :=
  .ofRingEquiv (f := g) fun x => mem_subfield_of_generators (S := (g : L →+* L).eqLocusField (.id L)) h x.2

variable [IsAlgClosed L]

theorem semilinear_degree_transfer (f : K →+* L) (hK : ∀ x, f x ∈ O) {τ : L} (t0 : τ ≠ 0) (l : O.valuation τ < 1)
    (al : Algebra.IsAlgebraic (Subfield.closure (Set.range (eval₂RingHom f τ))) L) {ω : K} (wei_121 : ω ≠ 0) :
    ∃ κ ∈ CompatibleRingLift O, κ τ = f ω * τ ∧ ∀ x, κ (f x) = f x := by
  have res : ∀ s, O.valuation s < 1 → ∀ P : K[X], O.valuation (P.eval₂ f s - f (P.coeff 0)) < 1 := fun s l P => by
    rw [← log_height_eval_le_2, map_mul]
    exact mul_lt_one_of_le_of_lt_3 (valuation_aeval_le_pow (eval_mem_weight_filtration hK (O.mem_of_valuation_le_one _ l.le) _)) l
  have h : Over (eval₂RingHom f τ) X O := fun P => ⟨mab_100 (res τ l P) (hK _), ⟨fun h => X_dvd_iff.2 <| by_contra fun n =>
    h.ne (valuation_eq_one_of_sub_lt_one_1 (res τ l P) (range_uncurry_const_singleton (hK _) (map_inv₀ f _ ▸ hK _) ((_root_.map_ne_zero f).2 n))), fun e => by
      have := res τ l P
      rwa [X_dvd_iff.1 e, map_zero, sub_zero] at this⟩⟩
  have inj : Function.Injective (eval₂RingHom f τ) := (injective_iff_map_eq_zero _).2 fun P e => by_contra fun p0 => by
    obtain ⟨n, Q, nd, rfl⟩ := WfDvdMonoid.max_power_factor p0 irreducible_X
    rw [map_mul, map_pow, coe_eval₂RingHom, eval₂_X] at e
    exact nd ((h Q).2.1 (by
      rw [coe_eval₂RingHom, (mul_eq_zero.1 e).resolve_left (pow_ne_zero _ t0), map_zero]; exact zero_lt_one))
  have hF := is_fraction_field_closure_range inj
  obtain ⟨κ, hκ⟩ : ∃ κ : L ≃+* L, ∀ P, κ (eval₂RingHom f τ P) = P.eval₂ f (f ω * τ) := by
    letI := (eval₂RingHom f τ).toAlgebra
    haveI : Module.IsTorsionFree K[X] L := Module.isTorsionFree_iff_algebraMap_injective.2 inj
    haveI : IsAlgClosure K[X] L := ⟨inferInstance, ⟨exists_nonzero_annihilating_polynomial hF⟩⟩
    letI := invertibleOfNonzero wei_121
    refine ⟨IsAlgClosure.equivOfEquiv L L (algEquivCMulXAddC ω 0).toRingEquiv, fun P =>
      (IsAlgClosure.equivOfEquiv_algebraMap L L _ P).trans ?_⟩
    change eval₂ f τ (aeval (C ω * X + C 0) P) = _
    rw [← comp_eq_aeval, eval₂_comp]
    simp
  have l' : O.valuation (f ω * τ) < 1 := map_mul O.valuation _ _ ▸ mul_lt_one_of_le_of_lt_3 (valuation_aeval_le_pow (hK _)) l
  obtain ⟨g, hg⟩ := exists_galois_automorphism_of_residue (K := Subfield.closure (Set.range (eval₂RingHom f τ))) (fun x => (hF.mem x).imp fun _ => .symm)
    (fun x => (h x).1) (κ : L →+* L) (fun P => (hκ P).symm ▸ mab_100 (res _ l' P) (hK _)) (by
      rintro _ ⟨b, rfl⟩ i
      obtain ⟨P, e⟩ := hF.mem_of_integral_over_adjoin i
      rw [← e, RingHom.coe_coe, hκ, ← sub_sub_sub_cancel_right _ _ (f (P.coeff 0))]
      exact O.valuation.map_sub_lt (res _ l' P) (res τ l P))
  have e : ∀ P : K[X], (g.toRingEquiv.trans κ) (P.eval₂ f τ) = P.eval₂ f (f ω * τ) := fun P =>
    (congrArg κ (hF.algebraic_adjoin_of_dimension_gap g P)).trans (hκ P)
  exact ⟨g.toRingEquiv.trans κ, automorphism_mem_ring_stabilizer hF prime_X h hg, by simpa only [eval₂_X] using e X,
    fun x => by simpa only [eval₂_C] using e (C x)⟩

omit [IsAlgClosed L] [CharZero L] in
theorem eval_update_zero_mem_valuation_ring [DecidableEq σ] {i₀ : σ} (h : Over (eval_int_mv_polynomial T) (MvPolynomial.X i₀) O) {b : L}
    (hb : b ∈ Subfield.closure (Set.range (eval_int_mv_polynomial (Function.update T i₀ 0)))) : b ∈ O := by
  have z : ∀ (T : σ → L) (y : MvPolynomial σ ℤ), eval_int_mv_polynomial T (MvPolynomial.aeval (Function.update MvPolynomial.X i₀ 0) y) =
      eval_int_mv_polynomial (Function.update T i₀ 0) y := fun T y => by
    rw [eval_int_eq_aeval, eval_int_eq_aeval, MvPolynomial.comp_aeval_apply]
    congr 2
    funext i
    by_cases e : i = i₀ <;> simp [e]
  obtain ⟨x, y, rfl⟩ := exists_div_of_mem_closure hb
  by_cases frame_residual : eval_int_mv_polynomial (Function.update T i₀ 0) y = 0
  · rw [frame_residual, div_zero]; exact zero_mem _
  refine mem_atlas_of_linear_generators (w := eval_int_mv_polynomial (Function.update T i₀ 0) y) (z T y ▸ h.exists_adjoin_coeffs_of_valuation_cover fun ⟨w, e⟩ => frame_residual ?_) ?_
  · have := z (Function.update T i₀ 0) y
    rw [e, Function.update_idem] at this
    rw [← this]
    simp
  · rw [mul_div_cancel₀ _ frame_residual, ← z]
    exact (h _).1

theorem valuation_small_coordinate_estimate : valuation_extension_condition_16 := by
  intro σ L _ _ _ _ _ T hT i₀ E O s ι inverse_matrix_relations h hι h_arg_7773
  classical
  have := hT.isAlgebraic_field
  have hF := fraction_field_image_of_independent hT.1
  have d := independent_coordinate_valuation hT.1 h
  have := exists_galois_extension_of_solution (K := matrix_submodule T) (L := L)
  have t0 : T i₀ ≠ 0 := hT.1.ne_zero i₀
  have l : O.valuation (T i₀) < 1 := d.lt
  have fin : (⋃ b ∈ (s : Set L), Set.range fun g : L ≃ₐ[matrix_submodule T] L => g b - b).Finite :=
    s.finite_toSet.biUnion fun b _ => ((eventually_eq_of_finite b).comp (· - b)).range_finite
  choose! e k he using fun c (c0 : c ≠ 0) => d.valuation_pow_degree_le_of_total_degree_le (Algebra.IsIntegral.isIntegral c) c0
  obtain ⟨m, m0, hm⟩ : ∃ m, 0 < m ∧ ∀ c ∈ fin.toFinset, c ≠ 0 → e c ∣ m := ⟨(fin.toFinset.sup e).factorial,
    Nat.factorial_pos _, fun c hc c0 => Nat.dvd_factorial (he c c0).1 (Finset.le_sup hc)⟩
  obtain ⟨τ, hτ⟩ := IsAlgClosed.exists_pow_nat_eq (T i₀) m0
  obtain ⟨ω, hω⟩ := IsAlgClosed.exists_pow_nat_eq (ι τ / τ) inverse_matrix_relations
  have h_lt_532 : τ ≠ 0 := fun e => t0 (by rw [← hτ, e, zero_pow m0.ne'])
  have tez_100 : ω ^ (E * m) = 1 := by rw [pow_mul, hω, div_pow, ← map_pow, hτ, hι, div_self t0]
  let com_109 := Subfield.closure (Set.range (eval_int_mv_polynomial (Function.update T i₀ 0)))
  have hk : ∀ i, i ≠ i₀ → T i ∈ algebraicClosure com_109 L := fun i n =>
    algebraMap_mem (algebraicClosure com_109 L) ⟨T i, Subfield.subset_closure ⟨MvPolynomial.X i, by simp [n]⟩⟩
  obtain ⟨κ, h_arg_9567, shifted_commutator_sandwich_eq_zero, mul_106⟩ := semilinear_degree_transfer (O := O) (algebraMap (algebraicClosure com_109 L) L) (fun x =>
    (is_integral_adjoin_iff_monic_eval_eq_zero (algebraMap com_109 L)).1 (mem_algebraicClosure_iff'.1 x.2) O fun y => eval_update_zero_mem_valuation_ring h y.2) h_lt_532
    (not_le.1 fun n => l.not_ge (by rw [← hτ, map_pow]; exact one_le_pow_of_one_le' n m))
    (is_algebraic_of_field_inclusion hT fun i => Subfield.subset_closure (by
      obtain rfl | n := eq_or_ne i i₀
      exacts [⟨X ^ m, by simp [hτ]⟩, ⟨C ⟨_, hk i n⟩, eval₂_C _ _⟩]))
    (ω := ⟨ω, mem_algebraicClosure_iff'.2 (IsIntegral.of_pow (mul_pos inverse_matrix_relations m0) (tez_100 ▸ isIntegral_one))⟩)
    fun e => zero_ne_one (α := L) (by rw [← tez_100, show ω = 0 from congrArg Subtype.val e, zero_pow (mul_pos inverse_matrix_relations m0).ne'])
  replace shifted_commutator_sandwich_eq_zero : κ τ = ω * τ := shifted_commutator_sandwich_eq_zero
  have ad_mul_vec_eq_inclusion_mul_ad_mul_projection : ∀ i, i ≠ i₀ → κ (T i) = T i := fun i n => mul_106 ⟨_, hk i n⟩
  have scaled_product_le_scaled_sq : κ ω = ω := mul_106 ⟨ω, mem_algebraicClosure_iff'.2 (IsIntegral.of_pow (mul_pos inverse_matrix_relations m0) (tez_100 ▸ isIntegral_one))⟩
  have connected_invariant_open_comparison : ∀ i, (κ ^ i) τ = ω ^ i * τ := fun i => by
    induction i with
    | zero => rw [pow_zero, pow_zero, one_mul]; rfl
    | succ i ih =>
      rw [pow_succ', show (κ * κ ^ i) τ = κ ((κ ^ i) τ) from rfl, ih, map_mul, map_pow, scaled_product_le_scaled_sq, shifted_commutator_sandwich_eq_zero]
      ring
  refine ⟨κ, by rw [← hτ, ← pow_mul, map_pow, shifted_commutator_sandwich_eq_zero, mul_pow, mul_comm m, tez_100, one_mul], ad_mul_vec_eq_inclusion_mul_ad_mul_projection, fun b hb => h_arg_9567 b (h.mem_valuation_subring_of_over hb),
    fun b hb => ?_⟩
  obtain ⟨g, hg⟩ : ∃ g, g = (κ ^ E)⁻¹ * ι := ⟨_, rfl⟩
  have q : ∀ b, g b = b ↔ ι b = (κ ^ E) b := fun b => hg ▸ (κ ^ E).symm_apply_eq
  have h_loc_2971 : g τ = τ := (q _).2 (by rw [connected_invariant_open_comparison, hω, div_mul_cancel₀ _ h_lt_532])
  have coordinate_valuation_data : ∀ i, g (T i) = T i := fun i => by
    obtain rfl | n := eq_or_ne i i₀
    exacts [by rw [← hτ, map_pow, h_loc_2971], (q _).2 (by rw [hι, fixed_of_pow_fixed_near_one (ad_mul_vec_eq_inclusion_mul_ad_mul_projection i n)])]
  refine (q b).1 (by_contra fun ne => ne ?_)
  have c0 := sub_ne_zero.2 ne
  obtain ⟨r, hr⟩ := hm (g b - b) (fin.mem_toFinset.2 (Set.mem_biUnion hb ⟨algebraic_number_action_1 g coordinate_valuation_data, rfl⟩)) c0
  have f := (eventually_eq_of_finite (K := matrix_submodule T) b).range_finite
  refine eq_of_coefficient_map_eq d.nat (hg ▸ mul_mem (inv_mem (pow_mem h_arg_9567 E)) (automorphism_mem_ring_stabilizer hF MvPolynomial.X_prime h fun a i => h_arg_7773 a (mem_iff_is_integral.2 i)))
    (u := τ ^ (r * k (g b - b))) (by rw [map_zpow₀, h_loc_2971]) (Nat.factorial_ne_zero _) (eve_101 f.toFinset (fun i =>
      f.mem_toFinset.2 ⟨algebraic_number_action_1 (g ^ i) fun n => fixed_of_pow_fixed_near_one (coordinate_valuation_data n) i, rfl⟩) le_rfl)
    ((pow_left_inj₀ zero_le zero_le (Nat.one_le_iff_ne_zero.1 (he _ c0).1)).1 ((he _ c0).2.2.trans ?_))
  change O.valuation (T i₀) ^ _ = _
  rw [← hτ, map_pow, map_zpow₀, ← zpow_natCast, ← zpow_natCast, ← zpow_mul, ← zpow_mul, hr]
  congr 1
  push_cast
  ring

end finite_scale_index.H.polynomial_ideal_degree_condition
