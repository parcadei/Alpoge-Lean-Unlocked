import P.LocalOrbitComparison_M76098
set_option autoImplicit false

namespace ValuedFieldExtensions_3.DeterminantSemiInvariant
open MvPolynomial IntermediateField Filter ValuedFieldExtensions_6 E291425 ValuedFieldExtensions_6.lie_subspace_compatible
noncomputable section

section
variable {K V V' : Type} [Field K] [AddCommGroup V] [Module K V] [AddCommGroup V'] [Module K V'] {g : V → V} {δ : ℕ} {y : V}
def int_102 (K : Type) [Field K] [Module K V] (g : V → V) (y : V) : Prop := ∃ (m n : ℕ) (c : K), m < n ∧ g^[n] y = c • g^[m] y
variable (hg : ∀ (c : K) y, g (c • y) = c ^ δ • g y)
include hg
theorem iterate_eval_smul (n : ℕ) (c : K) (y : V) : g^[n] (c • y) = c ^ δ ^ n • g^[n] y := by
  induction n with
  | zero => simp
  | succ n ih => rw [Function.iterate_succ_apply', Function.iterate_succ_apply', ih, hg, ← pow_mul, pow_succ]
theorem int_102.smul (h : int_102 K g y) {c : K} (hc : c ≠ 0) : int_102 K g (c • y) := by
  obtain ⟨m, n, e, h1, h2⟩ := h
  exact ⟨m, n, c ^ δ ^ n * e * (c ^ δ ^ m)⁻¹, h1, by
    rw [iterate_eval_smul hg, iterate_eval_smul hg, h2, smul_smul, smul_smul, inv_mul_cancel_right₀ (pow_ne_zero _ hc)]⟩
theorem int_102.cont_diff_at_complex_linear_apply (h : int_102 K g y) : int_102 K g (g y) := by
  obtain ⟨m, n, e, h1, h2⟩ := h
  exact ⟨m, n, e ^ δ, h1, by
    rw [← Function.iterate_succ_apply, ← Function.iterate_succ_apply, Function.iterate_succ_apply', Function.iterate_succ_apply',
      h2, hg]⟩
theorem int_102.lift (h : int_102 K g y) (hδ : δ ≠ 0) {g' : V' → V'} {r : ℕ} {Z : V → V' → Prop} (step : ∀ v z, Z v z → Z (g v) (g' z))
    (scale : ∀ v z (c : K), c ≠ 0 → Z v z → Z (c • v) (c ^ r • z)) (fin : ∀ v, {z | Z v z}.Finite) {w : V'} (hw : Z y w) :
    int_102 K g' w := by
  obtain ⟨m, p, c, hc, he⟩ : ∃ (m p : ℕ) (c : K), c ≠ 0 ∧ g^[p + 1] (g^[m] y) = c • g^[m] y := by
    obtain ⟨m, n, c, h1, h2⟩ := h
    rcases eq_or_ne c 0 with rfl | hc
    · exact ⟨n, 0, 1, one_ne_zero, by rw [h2, iterate_eval_smul hg]; simp [hδ]⟩
    · obtain ⟨p, rfl⟩ := Nat.exists_eq_add_of_lt h1
      exact ⟨m, p, c, hc, by rw [← h2, ← Function.iterate_add_apply, add_comm, add_assoc]⟩
  have key : ∀ s, ∃ e : K, e ≠ 0 ∧ g^[(p + 1) * s + m] y = e • g^[m] y := fun s => by
    induction s with
    | zero => exact ⟨1, one_ne_zero, by simp⟩
    | succ s ih =>
      obtain ⟨e, h1, h2⟩ := ih
      exact ⟨e ^ δ ^ (p + 1) * c, mul_ne_zero (pow_ne_zero _ h1) hc, by
        rw [show (p + 1) * (s + 1) + m = (p + 1) + ((p + 1) * s + m) by ring, Function.iterate_add_apply, h2, iterate_eval_smul hg, he,
          smul_smul]⟩
  choose e e0 e1 using key
  have it : ∀ t, Z (g^[t] y) (g'^[t] w) := fun t => by
    induction t with
    | zero => exact hw
    | succ t ih => rw [Function.iterate_succ_apply', Function.iterate_succ_apply']; exact step _ _ ih
  obtain ⟨a, b, h1, h2⟩ := Set.Finite.exists_lt_map_eq_of_forall_mem (f := fun s : ℕ => (e s)⁻¹ ^ r • g'^[(p + 1) * s + m] w)
    (fun s => by
      have := scale _ _ _ (inv_ne_zero (e0 s)) (it ((p + 1) * s + m))
      rwa [e1, inv_smul_smul₀ (e0 s)] at this) (fin (g^[m] y))
  refine ⟨_, _, e b ^ r * (e a)⁻¹ ^ r, Nat.add_lt_add_right (Nat.mul_lt_mul_of_pos_left h1 p.succ_pos) m, ?_⟩
  rw [← smul_smul, show _ • _ = _ • _ from h2, inv_pow, smul_inv_smul₀ (pow_ne_zero _ (e0 b))]
end

theorem eval_homogeneous_smul {M δ : ℕ} {k : Type} [Field k] {F : Fin (M + 1) → OrthogonalTripotentDecomposition M k} (hF : ∀ j, (F j).IsHomogeneous δ) (c : k)
    (y : Fin (M + 1) → k) : cont_diff_at_complex_linear_apply F (c • y) = c ^ δ • cont_diff_at_complex_linear_apply F y := funext fun j => aeval_smul_of_homogeneous (hF j) c y

variable {σ : RationalUltrascale} {ι ι' : Type}

theorem map_eval_two_eq_projection {T : Type} {φ : σ.I → T → Prop} (h : ∀ u : σ.I → T, ∀ᶠ i in σ.U, φ i (u i)) : ∀ᶠ i in σ.U, ∀ a, φ i a :=
  by_contra fun hn => by
  obtain ⟨u, hu⟩ := ((Ultrafilter.eventually_not.2 hn).mono fun i h => not_forall.1 h).choice
  obtain ⟨i, a, b⟩ := (hu.and (h u)).exists
  exact a b
def optional_place_transition (y : ι → σ.Q) (i : σ.I) : ι → base_field := fun j => σ.rep (y j) i
def exists_congruent_lift_of_small_coordinates (u : σ.I → ι → base_field) : ι → σ.Q := fun j => ((fun i => u i j : σ.I → base_field) : σ.Q)
theorem congruent_lift_apply [Finite ι] (u : σ.I → ι → base_field) : ∀ᶠ i in σ.U, optional_place_transition (exists_congruent_lift_of_small_coordinates u) i = u i :=
  (eventually_all.2 fun j => σ.eventually_rep_mk_eq fun i => u i j).mono fun _ h => funext h
theorem integral_filtration_rounding_bound [Finite ι] (c : σ.Q) (y : ι → σ.Q) : ∀ᶠ i in σ.U, optional_place_transition (c • y) i = σ.rep c i • optional_place_transition y i :=
  (eventually_all.2 fun j => σ.submodule_limit_model_mul c (y j)).mono fun _ h => funext h
def affine_lie_morphism_of_torsion_fixed (P : MvPolynomial ι σ.Q) : MvPolynomial ι (σ.I → base_field) := ∑ α ∈ P.support, monomial α (σ.rep (P.coeff α))
def thi_100 (P : MvPolynomial ι σ.Q) (i : σ.I) : MvPolynomial ι base_field := MvPolynomial.map (Pi.evalRingHom (fun _ => base_field) i) (affine_lie_morphism_of_torsion_fixed P)
open Classical in
theorem representative_polynomial_coeff (P : MvPolynomial ι σ.Q) (i : σ.I) (α : ι →₀ ℕ) :
    (thi_100 P i).coeff α = if P.coeff α = 0 then 0 else σ.rep (P.coeff α) i := by
  rw [thi_100, coeff_map, affine_lie_morphism_of_torsion_fixed]
  simp only [coeff_sum, coeff_monomial, Finset.sum_ite_eq', mem_support_iff, ne_eq, ite_not]
  split_ifs <;> rfl
theorem exists_two_point_realization (P : MvPolynomial ι σ.Q) (α : ι →₀ ℕ) : ∀ᶠ i in σ.U, σ.rep (P.coeff α) i = (thi_100 P i).coeff α :=
  (σ.eventually_rep_eq_zero (P.coeff α)).mono fun i h => by
    rw [representative_polynomial_coeff]
    split_ifs with e
    exacts [h.2 e, rfl]
theorem homogeneous_representative_polynomial {P : MvPolynomial ι σ.Q} {δ : ℕ} (h : P.IsHomogeneous δ) (i : σ.I) : (thi_100 P i).IsHomogeneous δ := fun α hα =>
  h fun e => hα (by rw [representative_polynomial_coeff, if_pos e])
theorem eventually_representative_aeval (P : MvPolynomial ι σ.Q) (y : ι → σ.Q) : ∀ᶠ i in σ.U, σ.rep (aeval y P) i = aeval (optional_place_transition y i) (thi_100 P i) := by
  have e : MvPolynomial.map (Germ.coeRingHom (σ.U : Filter σ.I)) (affine_lie_morphism_of_torsion_fixed P) = P := by
    rw [affine_lie_morphism_of_torsion_fixed, map_sum]
    exact (Finset.sum_congr rfl fun α _ => (map_monomial _ _ _).trans (congrArg _ (σ.coe_rep _))).trans P.as_sum.symm
  have e' := map_eval (Germ.coeRingHom (σ.U : Filter σ.I)) (fun j => σ.rep (y j)) (affine_lie_morphism_of_torsion_fixed P)
  rw [e, show (Germ.coeRingHom (σ.U : Filter σ.I) ∘ fun j => σ.rep (y j)) = y from funext fun j => σ.coe_rep _] at e'
  exact (σ.eventually_rep_eq e'.symm).mono fun i h => h.trans (map_eval (Pi.evalRingHom (fun _ => base_field) i) _ _)
theorem ultrafilter_valuation_condition [Finite ι] [Finite ι'] (Γ : Ideal (MvPolynomial (ι ⊕ ι') σ.Q)) : ∃ Z : σ.I → (ι → base_field) → (ι' → base_field) → Prop,
    ∀ v z, Γ ≤ eval_eq_zero_of_mapped_theta_vanishing σ.Q (Sum.elim v z) ↔ ∀ᶠ i in σ.U, Z i (optional_place_transition v i) (optional_place_transition z i) := by
  obtain ⟨s, rfl⟩ : Γ.FG := IsNoetherian.noetherian Γ
  refine ⟨fun i v z => ∀ g ∈ s, aeval (Sum.elim v z) (thi_100 g i) = 0, fun v z => ?_⟩
  rw [Ideal.span_le, eventually_all_finset]
  refine forall₂_congr fun g _ => (σ.quotient_eq_iff_eventually_eq (a := aeval (Sum.elim v z) g) (b := 0)).trans (eventually_congr ?_)
  filter_upwards [eventually_representative_aeval g (Sum.elim v z), σ.zero_section_action] with i a b
  rw [a, b, show optional_place_transition (Sum.elim v z) i = Sum.elim (optional_place_transition v i) (optional_place_transition z i) from funext fun j => by cases j <;> rfl]

theorem induced_element_map (D : FermionicVacuumRelations σ) (j : Fin (D.M + 1)) : (D.F j).IsHomogeneous D.δ := fun α hα => by_contra fun e => hα (σ.quotient_eq_iff_eventually_eq.2 (by
  filter_upwards [D.lim j α, σ.zero_section_action] with i a b
  rw [a, b]; exact by_contra fun h => e (D.homogeneous_entries i j h)))
theorem coordinate_map_apply (D : FermionicVacuumRelations σ) (y : Fin (D.M + 1) → σ.Q) : ∀ᶠ i in σ.U, optional_place_transition (cont_diff_at_complex_linear_apply D.F y) i = cont_diff_at_complex_linear_apply (D.f i) (optional_place_transition y i) := by
  filter_upwards [eventually_all.2 fun j => eventually_representative_aeval (D.F j) y, eventually_all.2 fun j => (eventually_all_finite
    (Finsupp.finite_of_nat_weight_le (1 : Fin (D.M + 1) → ℕ) (fun _ => one_ne_zero) D.δ)).2 fun α _ =>
      (D.lim j α).and (exists_two_point_realization (D.F j) α)] with i a b
  refine funext fun j => (a j).trans (congrArg _ (MvPolynomial.ext _ _ fun α => by_contra fun e => ?_))
  refine e ((b j α (le_of_eq (by_contra fun h => e ?_))).elim fun c d => d.symm.trans c)
  have c : (D.f i j).coeff α = 0 := by_contra fun c => h (D.homogeneous_entries i j c)
  rw [c]; exact by_contra fun c => h (homogeneous_representative_polynomial (induced_element_map D j) i c)

def exists_ring_maps_with_nilpotent_images (t : σ.I → base_field ≃ₐ[ℚ] base_field) : σ.Q →+* σ.Q where
  toFun a := ((fun i => t i (σ.rep a i) : σ.I → base_field) : σ.Q)
  map_one' := Germ.coe_eq.2 (σ.exists_submodule_limit_model_1.mono fun i h => (congrArg (t i) h).trans (map_one _))
  map_zero' := Germ.coe_eq.2 (σ.zero_section_action.mono fun i h => (congrArg (t i) h).trans (map_zero _))
  map_mul' a b := Germ.coe_eq.2 ((σ.submodule_limit_model_mul a b).mono fun i h => (congrArg (t i) h).trans (map_mul _ _ _))
  map_add' a b := Germ.coe_eq.2 ((σ.submodule_limit_model_add a b).mono fun i h => (congrArg (t i) h).trans (map_add _ _ _))
theorem theta_eq_iff_mem_orbit {a : σ.Q} : ArithmeticProjectorData a ↔ ∀ τ ∈ Set.range (exists_ring_maps_with_nilpotent_images (σ := σ)), τ a = a := by
  refine ⟨?_, fun h => ?_⟩
  · rintro h _ ⟨t, rfl⟩
    exact Eq.trans (Germ.coe_eq.2 (h.mono fun i ⟨q, e⟩ => by show t i _ = _; rw [e, map_ratCast])) (σ.coe_rep a)
  · refine (map_eval_two_eq_projection (φ := fun i (t : base_field ≃ₐ[ℚ] base_field) => t (σ.rep a i) = σ.rep a i) fun t =>
      Germ.coe_eq.1 ((h _ ⟨t, rfl⟩).trans (σ.coe_rep a).symm)).mono fun i h => ?_
    obtain ⟨q, e⟩ := (InfiniteGalois.mem_range_algebraMap_iff_fixed _).2 h
    exact ⟨q, e.symm.trans (eq_ratCast _ q)⟩

theorem smul_mem_of_projector_data (D : FermionicVacuumRelations σ) {y : Fin (D.M + 1) → σ.Q} (h0 : y ≠ 0) (h1 : D.I ≤ eval_eq_zero_of_mapped_theta_vanishing σ.Q y)
    (h2 : ∀ᶠ i in σ.U, int_102 base_field (cont_diff_at_complex_linear_apply (D.f i)) (optional_place_transition y i)) {c : σ.Q} (hc : c ≠ 0) (h3 : ∀ j, ArithmeticProjectorData (c * y j)) : c • y ∈ D.P := by
  refine ⟨smul_ne_zero hc h0, eval_homogeneous_mul_2 D.hom (fun _ _ h _ => h1 h) c, h3, ?_⟩
  filter_upwards [h2, integral_filtration_rounding_bound c y, σ.eventually_rep_eq_zero c] with i a b d
  show int_102 base_field (cont_diff_at_complex_linear_apply (D.f i)) (optional_place_transition (c • y) i)
  rw [b]; exact a.smul (eval_homogeneous_smul (D.homogeneous_entries i)) fun e => hc (d.1 e)

theorem isi_100 : matrix_descent_1 := fun σ D => by
  obtain ⟨L, _, _, x, hx, -⟩ := exists_generic_evaluation D.I D.prime
  have e := annihilator_up.trans hx
  have hδ : D.δ ≠ 0 := (zero_lt_two.trans_le D.two).ne'
  have hd : ∀ G ∉ D.I, ∃ p ∈ D.P, aeval p G ≠ 0 := fun G hG => by_contra fun hn => hG (by
    rw [← sum_homogeneousComponent G]
    refine sum_mem fun m _ => by_contra fun a => ?_
    obtain ⟨p, hp, b⟩ := D.dense _ m (homogeneousComponent_isHomogeneous m G) a
    have := pairing_polynomial_eq_const_mul (x := p) (G := G) (H := 0) (β := 0) (Set.infinite_range_of_injective
      (f := fun n : ℕ => ((n + 1 : ℕ) : σ.Q)) (Nat.cast_injective.comp Nat.succ_injective)) (by
        rintro _ ⟨n, rfl⟩
        rw [zero_mul]
        exact by_contra fun c => hn ⟨_, smul_mem_of_projector_data D.toFermionicVacuumRelations hp.1 hp.2.1 hp.2.2.2 (Nat.cast_ne_zero.2 n.succ_ne_zero) fun j =>
          theta_eq_iff_mem_orbit.2 fun τ hτ => by rw [map_mul, map_natCast, theta_eq_iff_mem_orbit.1 (hp.2.2.1 j) τ hτ], c⟩)
    exact b ((coeff_eq_aeval_homogeneous_component G m).symm.trans (by rw [this]; simp)))
  obtain ⟨l, hl⟩ : ∃ l, up σ.Q x l ≠ 0 := by
    obtain ⟨p, hp, -⟩ := hd 1 ((Ideal.ne_top_iff_one _).1 D.prime.ne_top)
    obtain ⟨l, hl⟩ := Function.ne_iff.1 hp.1
    exact ⟨l, fun h => hl ((aeval_X p l).symm.trans (hp.2.1 (e.le ((aeval_X _ l).trans h))))⟩
  obtain ⟨C⟩ := local_orbit_comparison (Set.range (exists_ring_maps_with_nilpotent_images (σ := σ))) (Y := D.P) hδ adjoin_eq_top_of_tower (by rw [e]; exact D.hom) hl (induced_element_map D.toFermionicVacuumRelations)
    (by rw [e]; exact D.maps) (by rw [e]; exact D.nd) (by rw [e]; exact D.dim) (by rw [e]; exact fun p hp => hp.2.1)
    (by rw [e]; exact hd) fun p hp τ hτ => ⟨fun i => theta_eq_iff_mem_orbit.1 (hp.2.2.1 i) τ hτ, by
      obtain ⟨c, hc⟩ := D.trace_span_of_paired_scalars p hp
      exact ⟨c, fun h => hc.1 (by rw [h, zero_smul]), fun i => theta_eq_iff_mem_orbit.1 (hc.2.2.1 i) τ hτ⟩⟩
  let E : FermionicVacuumRelations σ := ⟨C.N, D.δ, D.two, fun i j => thi_100 (C.G j) i, fun i j => homogeneous_representative_polynomial (C.homogeneous_1 j) i, C.G, fun j α => exists_two_point_realization _ α, C.I,
    C.prime, C.hom, C.maps, C.nd⟩
  obtain ⟨Z, int_109⟩ := ultrafilter_valuation_condition C.Γ
  have hZ' : ∀ v z, (∀ᶠ i in σ.U, Z i (v i) (z i)) → C.Γ ≤ eval_eq_zero_of_mapped_theta_vanishing σ.Q (Sum.elim (exists_congruent_lift_of_small_coordinates v) (exists_congruent_lift_of_small_coordinates z)) := fun v z h => (int_109 _ _).2 (by
    filter_upwards [h, congruent_lift_apply v, congruent_lift_apply z] with i a b c
    rwa [b, c])
  have map_zeta_ratio_inv_action := map_eval_two_eq_projection (φ := fun i (u : _ × _) => Z i u.1 u.2 → Z i (cont_diff_at_complex_linear_apply (D.f i) u.1) (cont_diff_at_complex_linear_apply (E.f i) u.2)) fun u =>
    Ultrafilter.eventually_imp.2 fun h => by
      filter_upwards [(int_109 _ _).1 (C.step _ _ (hZ' _ _ h)), coordinate_map_apply D.toFermionicVacuumRelations (exists_congruent_lift_of_small_coordinates fun i => (u i).1), coordinate_map_apply E (exists_congruent_lift_of_small_coordinates fun i => (u i).2),
        congruent_lift_apply fun i => (u i).1, congruent_lift_apply fun i => (u i).2] with i a b c d d'
      rw [← d, ← d', ← b, ← c]; exact a
  have determinant_product_equations_of_fintype := map_eval_two_eq_projection (φ := fun i (u : _ × _ × base_field) => u.2.2 ≠ 0 ∧ Z i u.1 u.2.1 → Z i (u.2.2 • u.1) (u.2.2 ^ C.r • u.2.1)) fun u =>
    Ultrafilter.eventually_imp.2 fun h => by
      obtain ⟨c, hc⟩ : ∃ c : σ.Q, ∀ᶠ i in σ.U, σ.rep c i = (u i).2.2 := ⟨_, σ.eventually_rep_mk_eq fun i => (u i).2.2⟩
      obtain ⟨i, a, b, d⟩ := (h.and (hc.and (σ.eventually_rep_eq_zero c))).exists
      filter_upwards [(int_109 _ _).1 (C.scale _ _ c (fun e => a.1 (b.symm.trans (d.2 e))) (hZ' _ _ (h.mono fun _ h => h.2))),
        integral_filtration_rounding_bound c (exists_congruent_lift_of_small_coordinates fun i => (u i).1), integral_filtration_rounding_bound (c ^ C.r) (exists_congruent_lift_of_small_coordinates fun i => (u i).2.1), congruent_lift_apply fun i => (u i).1,
        congruent_lift_apply fun i => (u i).2.1, hc, σ.submodule_limit_model_pow c C.r] with i a b c d d' f g
      rwa [b, c, d, d', g, f] at a
  have unit_equation_ratio_height_le := map_eval_two_eq_projection (φ := fun i (u : _ × (ℕ → _)) => (∀ n, Z i u.1 (u.2 n)) → ¬ Function.Injective u.2) fun u =>
    Ultrafilter.eventually_imp.2 fun h => by
      obtain ⟨a, b, h1, h2⟩ := Set.Finite.exists_lt_map_eq_of_forall_mem (f := fun n : ℕ => exists_congruent_lift_of_small_coordinates fun i => (u i).2 n)
        (fun n => hZ' _ _ (h.mono fun _ h => h n)) (C.fin (exists_congruent_lift_of_small_coordinates fun i => (u i).1))
      filter_upwards [congruent_lift_apply fun i => (u i).2 a, congruent_lift_apply fun i => (u i).2 b] with i c d f
      exact h1.ne (f (c.symm.trans ((congrArg (optional_place_transition · i) h2).trans d)))
  refine ⟨⟨E, D.κ, D.pos, C.dim, fun y hy => ?_, fun G _ _ hG => ?_⟩, C.lin, C.tendsto_of_completion_fixed⟩
  · have a0 : cont_diff_at_complex_linear_apply C.G y ≠ 0 := fun h => hy.1 (C.nd y hy.2.1 h)
    obtain ⟨l, hl⟩ := Function.ne_iff.1 a0
    replace hl : aeval y (C.G l) ≠ 0 := hl
    refine ⟨_, smul_mem_of_projector_data E a0 (fun P hP => (aeval_bind₁ y C.G P).symm.trans (hy.2.1 (C.maps P hP))) ?_ (inv_ne_zero hl) fun j =>
      theta_eq_iff_mem_orbit.2 fun τ hτ => ?_⟩
    · filter_upwards [hy.2.2.2, coordinate_map_apply E y] with i a b
      exact b ▸ int_102.cont_diff_at_complex_linear_apply (eval_homogeneous_smul (E.homogeneous_entries i)) a
    · have := mem_vanishing_ideal_iff_aeval_eq_zero.1 (hy.2.1 (C.twist τ hτ j l))
      have s := map_aeval_eq_aeval_map_of_compatible τ τ (fun _ => rfl) fun i => theta_eq_iff_mem_orbit.1 (hy.2.2.1 i) τ hτ
      rw [map_sub, map_mul, map_mul, ← s, ← s, sub_eq_zero] at this
      rw [inv_mul_eq_div, map_div₀, div_eq_div_iff ((map_ne_zero τ).2 hl) hl]
      exact this.trans (mul_comm _ _)
  · obtain ⟨p, hp, z, a1, a2, a3, le_one_sub_inv_mul⟩ := C.dense (G * X 0) fun h => (C.prime.mem_or_mem h).elim hG fun h =>
      X_ne_zero _ (C.lin _ h (isHomogeneous_X _ _))
    rw [map_mul, aeval_X, mul_ne_zero_iff] at le_one_sub_inv_mul
    refine ⟨z, ⟨Function.ne_iff.2 ⟨0, le_one_sub_inv_mul.2⟩, a2, fun j => theta_eq_iff_mem_orbit.2 fun τ hτ => a3 τ hτ j, ?_⟩, le_one_sub_inv_mul.1⟩
    filter_upwards [hp.2.2.2, (int_109 _ _).1 a1, map_zeta_ratio_inv_action, determinant_product_equations_of_fintype, unit_equation_ratio_height_le] with i evr_100 blm_100 def_100 par_102 auxiliary_height_bound
    exact int_102.lift (eval_homogeneous_smul (D.homogeneous_entries i)) evr_100 hδ (fun v z => def_100 (v, z)) (fun v z c hc h => par_102 (v, z, c) ⟨hc, h⟩)
      (fun v => by_contra fun h => auxiliary_height_bound (v, fun n => (Set.Infinite.natEmbedding _ h n).1)
        (fun n => (Set.Infinite.natEmbedding _ h n).2) (Subtype.val_injective.comp (Set.Infinite.natEmbedding _ h).injective)) blm_100

end
end ValuedFieldExtensions_3.DeterminantSemiInvariant
