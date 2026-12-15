import P.ISupWeightPos_M04073
set_option autoImplicit false
set_option maxSynthPendingDepth 3

namespace ValuedFieldExtensions_6
open MvPolynomial IntermediateField Filter E291425 ENNReal
noncomputable section

structure RationalUltrascale : Type 1 where
  I : Type
  U : Ultrafilter I
  J : I → ℝ
  tendsto_div_zero_of_mul_lt_denominator : Tendsto J U atTop

namespace RationalUltrascale
variable (σ : RationalUltrascale) {ι : Type} [Fintype ι]
abbrev Q : Type := Germ (σ.U : Filter σ.I) base_field
instance : Algebra base_field σ.Q := ((Germ.coeRingHom (σ.U : Filter σ.I)).comp (Pi.constRingHom σ.I base_field)).toAlgebra
instance : CharZero σ.Q := charZero_of_injective_algebraMap (algebraMap base_field σ.Q).injective
instance : IsAlgClosed σ.Q := .of_exists_root _ fun p hm hi => by
  obtain ⟨P, rfl, h1, h2⟩ := Polynomial.lifts_and_natDegree_eq_and_monic
    (Polynomial.mem_lifts_of_surjective (f := Germ.coeRingHom (σ.U : Filter σ.I)) Quot.mk_surjective p) hm
  choose x hx using fun i => IsAlgClosed.exists_root (P.map (Pi.evalRingHom (fun _ => base_field) i))
    (Polynomial.natDegree_pos_iff_degree_pos.1 (by rw [h2.natDegree_map, h1]; exact hi.natDegree_pos)).ne'
  refine ⟨Germ.coeRingHom _ x, ?_⟩
  rw [Polynomial.eval_map, Polynomial.eval₂_at_apply, show P.eval x = 0 from funext fun i =>
    (Polynomial.eval₂_at_apply (Pi.evalRingHom (fun _ => base_field) i) x).symm.trans ((Polynomial.eval_map _ _).symm.trans (hx i)),
    map_zero]
def rep (a : σ.Q) : σ.I → base_field := Quotient.out a
def uniform_bound_of_projective_generators (f : σ.I → ℝ) : ℝ≥0∞ := limsup (fun i => ENNReal.ofReal (f i / σ.J i)) σ.U
def recursive_weight_bound (a : ι → σ.Q) : ℝ≥0∞ := σ.uniform_bound_of_projective_generators fun i => affineHeight_1 fun j => σ.rep (a j) i
def exists_integral_tuple_nonvanishing (a : σ.Q) : ℝ≥0∞ := σ.uniform_bound_of_projective_generators fun i => base_field_height (σ.rep a i)
def complex_polynomial_ideal_degree_condition (a : σ.Q) (D : ℕ) : Prop := ∀ᶠ i in σ.U, (minpoly ℚ (σ.rep a i)).natDegree ≤ D
def projective_point_field_condition (a : σ.Q) : Prop := (∃ D, σ.complex_polynomial_ideal_degree_condition a D) ∧ σ.exists_integral_tuple_nonvanishing a = 0 ∧ σ.recursive_weight_bound ![1, a] ≠ ⊤

structure WittCoordinateLift (Ω : Type) [Field Ω] [Algebra base_field Ω] where
  O : ValuationSubring Ω
  φ : O →+* σ.Q
  exists_level_compatible_map : Over base_field O
  const : ∀ c, φ ⟨_, exists_level_compatible_map c⟩ = algebraMap _ _ c
  ker : ∀ a : O, φ a = 0 ↔ O.valuation a < 1
open Classical in
def WittCoordinateLift.val {σ : RationalUltrascale} {Ω : Type} [Field Ω] [Algebra base_field Ω] (e : σ.WittCoordinateLift Ω) (a : Ω) : σ.Q :=
  if h : a ∈ e.O then e.φ ⟨a, h⟩ else 0

theorem coe_rep (a : σ.Q) : ((σ.rep a : σ.I → base_field) : σ.Q) = a := Quotient.out_eq' a
theorem eventually_rep_mk_eq (f : σ.I → base_field) : ∀ᶠ i in σ.U, σ.rep (f : σ.Q) i = f i := Germ.coe_eq.1 (σ.coe_rep _)
theorem quotient_eq_iff_eventually_eq {a b : σ.Q} : a = b ↔ ∀ᶠ i in σ.U, σ.rep a i = σ.rep b i := ⟨fun h => h ▸ .of_forall fun _ => rfl, fun h =>
  (σ.coe_rep a).symm.trans ((Germ.coe_eq.2 h).trans (σ.coe_rep b))⟩
theorem eventually_rep_eq {a : σ.Q} {f : σ.I → base_field} (h : a = f) : ∀ᶠ i in σ.U, σ.rep a i = f i := h ▸ σ.eventually_rep_mk_eq f
theorem exists_submodule_limit_model_1 : ∀ᶠ i in σ.U, σ.rep 1 i = 1 := σ.eventually_rep_mk_eq fun _ => 1
theorem zero_section_action : ∀ᶠ i in σ.U, σ.rep 0 i = 0 := σ.eventually_rep_mk_eq fun _ => 0
theorem submodule_limit_of_constant (c : base_field) : ∀ᶠ i in σ.U, σ.rep (algebraMap base_field σ.Q c) i = c := σ.eventually_rep_mk_eq fun _ => c
theorem submodule_limit_model_add (a b : σ.Q) : ∀ᶠ i in σ.U, σ.rep (a + b) i = σ.rep a i + σ.rep b i :=
  σ.eventually_rep_eq (f := σ.rep a + σ.rep b) (by rw [Germ.coe_add, coe_rep, coe_rep])
theorem submodule_limit_model_mul (a b : σ.Q) : ∀ᶠ i in σ.U, σ.rep (a * b) i = σ.rep a i * σ.rep b i :=
  σ.eventually_rep_eq (f := σ.rep a * σ.rep b) (by rw [Germ.coe_mul, coe_rep, coe_rep])
theorem submodule_limit_model_inv_1 (a : σ.Q) : ∀ᶠ i in σ.U, σ.rep a⁻¹ i = (σ.rep a i)⁻¹ :=
  σ.eventually_rep_eq (f := (σ.rep a)⁻¹) (by rw [Germ.coe_inv, coe_rep])
theorem submodule_limit_model_pow (a : σ.Q) (n : ℕ) : ∀ᶠ i in σ.U, σ.rep (a ^ n) i = σ.rep a i ^ n :=
  σ.eventually_rep_eq (f := σ.rep a ^ n) (by rw [Germ.coe_pow, coe_rep])
theorem eventually_rep_eq_zero (a : σ.Q) : ∀ᶠ i in σ.U, σ.rep a i = 0 ↔ a = 0 := by
  rcases eq_or_ne a 0 with rfl | h
  · exact σ.zero_section_action.mono fun i h => by simp [h]
  · exact (Ultrafilter.eventually_not.2 fun e => h ((σ.coe_rep a).symm.trans (Germ.coe_eq.2 e))).mono fun i e =>
      iff_of_false e h
theorem eventually_ne_zero_of_meromorphic_germ {a : ι → σ.Q} (h : a ≠ 0) : ∀ᶠ i in σ.U, (fun j => σ.rep (a j) i) ≠ 0 := by
  obtain ⟨j, hj⟩ := Function.ne_iff.1 h
  exact (σ.eventually_rep_eq_zero (a j)).mono fun i h e => hj (h.1 (congrFun e j))
theorem exists_submodule_model_bound {τ : Type} (y : τ → σ.Q)
    (P : MvPolynomial τ base_field) : ∀ᶠ i in σ.U, σ.rep (aeval y P) i = aeval (fun j => σ.rep (y j) i) P := by
  induction P using MvPolynomial.induction_on with
  | C c => simp only [aeval_C]; exact σ.submodule_limit_of_constant c
  | add p q hp hq => filter_upwards [hp, hq, σ.submodule_limit_model_add (aeval y p) (aeval y q)] with i a b c; rw [map_add, map_add, c, a, b]
  | mul_X p j hp => filter_upwards [hp, σ.submodule_limit_model_mul (aeval y p) (y j)] with i a c; rw [map_mul, map_mul, aeval_X, aeval_X, c, a]
theorem representative_ring_identities (a b : σ.Q) (c : base_field) (n : ℕ) : ∀ᶠ i in σ.U, σ.rep (a + b) i = σ.rep a i + σ.rep b i ∧
    σ.rep (a * b) i = σ.rep a i * σ.rep b i ∧ σ.rep a⁻¹ i = (σ.rep a i)⁻¹ ∧ σ.rep (a ^ n) i = σ.rep a i ^ n ∧
    σ.rep (algebraMap base_field σ.Q c) i = c ∧ (σ.rep a i = 0 ↔ a = 0) := (σ.submodule_limit_model_add a b).and ((σ.submodule_limit_model_mul a b).and ((σ.submodule_limit_model_inv_1 a).and
    ((σ.submodule_limit_model_pow a n).and ((σ.submodule_limit_of_constant c).and (σ.eventually_rep_eq_zero a)))))
theorem eventually_coeff_eq_representative (χ : Polynomial σ.Q) : ∃ p : σ.I → Polynomial base_field, (∀ᶠ i in σ.U, (p i).natDegree = χ.natDegree ∧
    ∀ n, (p i).coeff n = 0 ∧ χ.coeff n = 0 ∨ n ∈ χ.support ∧ (p i).coeff n = σ.rep (χ.coeff n) i) ∧
    ∀ a, ∀ᶠ i in σ.U, σ.rep (χ.eval a) i = (p i).eval (σ.rep a i) ∧
      σ.rep (χ.derivative.eval a) i = (p i).derivative.eval (σ.rep a i) := by
  obtain ⟨P, hP⟩ : ∃ P : Polynomial (σ.I → base_field), ∀ n, P.coeff n = if n ∈ χ.support then σ.rep (χ.coeff n) else 0 :=
    ⟨∑ n ∈ χ.support, Polynomial.monomial n (σ.rep (χ.coeff n)), fun n => by
      simp only [Polynomial.finset_sum_coeff, Polynomial.coeff_monomial, Finset.sum_ite_eq']⟩
  have e : P.map (Germ.coeRingHom (σ.U : Filter σ.I)) = χ := Polynomial.ext fun n => by
    rw [Polynomial.coeff_map, hP]
    split_ifs with h
    exacts [σ.coe_rep _, (map_zero _).trans (Polynomial.notMem_support_iff.1 h).symm]
  have ev : ∀ (P : Polynomial (σ.I → base_field)) (a : σ.Q), ∀ᶠ i in σ.U, σ.rep ((P.map (Germ.coeRingHom (σ.U : Filter σ.I))).eval a) i =
      (P.map (Pi.evalRingHom (fun _ => base_field) i)).eval (σ.rep a i) := fun P a =>
    (σ.eventually_rep_eq (f := P.eval (σ.rep a)) (by
      rw [Polynomial.eval_map]
      exact (congrArg (P.eval₂ _) (σ.coe_rep a).symm).trans (Polynomial.eval₂_at_apply _ (σ.rep a)))).mono fun i h =>
      h.trans ((Polynomial.eval₂_at_apply (Pi.evalRingHom (fun _ => base_field) i) _).symm.trans (Polynomial.eval_map _ _).symm)
  refine ⟨fun i => P.map (Pi.evalRingHom (fun _ => base_field) i), ?_, fun a => ?_⟩
  · filter_upwards [(eventually_all_finset χ.support).2 fun n _ => σ.eventually_rep_eq_zero (χ.coeff n)] with i h
    have c : ∀ n, (P.map (Pi.evalRingHom (fun _ => base_field) i)).coeff n = 0 ∧ χ.coeff n = 0 ∨
        n ∈ χ.support ∧ (P.map (Pi.evalRingHom (fun _ => base_field) i)).coeff n = σ.rep (χ.coeff n) i := fun n => by
      rw [Polynomial.coeff_map, hP]
      split_ifs with h
      exacts [.inr ⟨h, rfl⟩, .inl ⟨rfl, Polynomial.notMem_support_iff.1 h⟩]
    refine ⟨Polynomial.natDegree_eq_of_degree_eq (congrArg Finset.max (Finset.ext fun n => ?_)), c⟩
    rw [Polynomial.mem_support_iff, Polynomial.mem_support_iff]
    rcases c n with q | q
    exacts [by simp only [q.1, q.2, ne_eq, not_true], by rw [q.2, Ne, h n q.1]]
  · simpa only [← Polynomial.derivative_map, e] using (ev P a).and (ev P.derivative a)
theorem exists_rational_shift_diagonal {X : Type} (Φ : ℕ → σ.I → X → Prop) (hm : ∀ n n' i x, n ≤ n' → Φ n' i x → Φ n i x)
    (h : ∀ n, ∀ᶠ i in σ.U, ∃ x, Φ n i x) : ∃ x : σ.I → X, ∀ n, ∀ᶠ i in σ.U, Φ n i (x i) := by
  classical
  obtain ⟨x, hx⟩ := ((h 0).mono fun i h =>
    Nat.findGreatest_spec (P := fun n => ∃ x, Φ n i x) (Nat.zero_le ⌊σ.J i⌋₊) h).choice
  refine ⟨x, fun n => ?_⟩
  filter_upwards [hx, h n, σ.tendsto_div_zero_of_mul_lt_denominator.eventually_ge_atTop n] with i a b c
  exact hm _ _ _ _ (Nat.le_findGreatest (Nat.le_floor c) b) a

def valuation_aggregate_1 (f : σ.I → ℝ≥0∞) : ℝ≥0∞ := limsup (fun i => f i / ENNReal.ofReal (σ.J i)) σ.U
theorem tendsto_normalized_quotient (f : σ.I → ℝ≥0∞) : Tendsto (fun i => f i / ENNReal.ofReal (σ.J i)) σ.U (nhds (σ.valuation_aggregate_1 f)) := by
  have h : Tendsto (fun i => f i / ENNReal.ofReal (σ.J i)) σ.U (nhds _) :=
    (σ.U.map fun i => f i / ENNReal.ofReal (σ.J i)).le_nhds_lim
  rwa [valuation_aggregate_1, h.limsup_eq]
theorem padic_limit_eq_of_congruent (f : σ.I → ℝ) : σ.uniform_bound_of_projective_generators f = σ.valuation_aggregate_1 fun i => ENNReal.ofReal (f i) := limsup_congr ((σ.tendsto_div_zero_of_mul_lt_denominator.eventually_gt_atTop 0).mono fun _ h => ofReal_div_of_pos h)
theorem valuation_functional_mono {f g : σ.I → ℝ≥0∞} (h : ∀ᶠ i in σ.U, f i ≤ g i) : σ.valuation_aggregate_1 f ≤ σ.valuation_aggregate_1 g := le_of_tendsto_of_tendsto (σ.tendsto_normalized_quotient f) (σ.tendsto_normalized_quotient g)
  (h.mono fun _ h => ENNReal.div_le_div_right h _)
theorem weight_add_2 (f g : σ.I → ℝ≥0∞) : σ.valuation_aggregate_1 (fun i => f i + g i) = σ.valuation_aggregate_1 f + σ.valuation_aggregate_1 g := tendsto_nhds_unique (σ.tendsto_normalized_quotient _)
  (by simpa only [ENNReal.add_div] using (σ.tendsto_normalized_quotient f).add (σ.tendsto_normalized_quotient g))
theorem valuation_functional_const_mul {c : ℝ≥0∞} (hc : c ≠ ⊤) (f : σ.I → ℝ≥0∞) : σ.valuation_aggregate_1 (fun i => c * f i) = c * σ.valuation_aggregate_1 f := tendsto_nhds_unique (σ.tendsto_normalized_quotient _)
  (by simpa only [mul_div_assoc] using ENNReal.Tendsto.const_mul (σ.tendsto_normalized_quotient f) (.inr hc))
theorem normalized_limit_const {c : ℝ≥0∞} (hc : c ≠ ⊤) : σ.valuation_aggregate_1 (fun _ => c) = 0 := tendsto_nhds_unique (σ.tendsto_normalized_quotient _)
  (ENNReal.div_top (a := c) ▸ ENNReal.Tendsto.const_div (tendsto_ofReal_atTop.comp σ.tendsto_div_zero_of_mul_lt_denominator) (.inr hc))
theorem filter_weight_le_of_eventually_le {f g : σ.I → ℝ} {p q C : ℝ} (hp : 0 ≤ p) (hq : 0 ≤ q) (h : ∀ᶠ i in σ.U, p * f i ≤ q * g i + C) :
    ENNReal.ofReal p * σ.uniform_bound_of_projective_generators f ≤ ENNReal.ofReal q * σ.uniform_bound_of_projective_generators g := by
  rw [padic_limit_eq_of_congruent, padic_limit_eq_of_congruent, ← σ.valuation_functional_const_mul ofReal_ne_top, ← σ.valuation_functional_const_mul ofReal_ne_top, ← add_zero (σ.valuation_aggregate_1 fun i => .ofReal q * _),
    ← σ.normalized_limit_const (c := .ofReal C) ofReal_ne_top, ← weight_add_2]
  refine σ.valuation_functional_mono (h.mono fun i h => ?_)
  rw [← ofReal_mul hp, ← ofReal_mul hq]
  exact (ofReal_le_ofReal h).trans ofReal_add_le
theorem projective_bound_add_le (f g : σ.I → ℝ) : σ.uniform_bound_of_projective_generators (fun i => f i + g i) ≤ σ.uniform_bound_of_projective_generators f + σ.uniform_bound_of_projective_generators g := by
  rw [padic_limit_eq_of_congruent, padic_limit_eq_of_congruent, padic_limit_eq_of_congruent, ← weight_add_2]
  exact σ.valuation_functional_mono (.of_forall fun i => ofReal_add_le)
theorem projective_generator_bound_eq_one : σ.uniform_bound_of_projective_generators σ.J = 1 := (limsup_congr ((σ.tendsto_div_zero_of_mul_lt_denominator.eventually_gt_atTop 0).mono fun _ h => by
  rw [div_self h.ne', ofReal_one])).trans (limsup_const 1)
theorem eventually_le_of_normalized_bound_lt {f : σ.I → ℝ} {c : ℝ} (h : σ.uniform_bound_of_projective_generators f < ENNReal.ofReal c) : ∀ᶠ i in σ.U, f i ≤ c * σ.J i := ((eventually_lt_of_limsup_lt h).and (σ.tendsto_div_zero_of_mul_lt_denominator.eventually_gt_atTop 0)).mono
  fun _ h => (div_le_iff₀ h.2).1 (ofReal_lt_ofReal_iff'.1 h.1).1.le
theorem filter_value_congr {f g : σ.I → ℝ} (h : ∀ᶠ i in σ.U, f i = g i) : σ.uniform_bound_of_projective_generators f = σ.uniform_bound_of_projective_generators g :=
  limsup_congr (h.mono fun _ h => by rw [h])
theorem eventually_affine_height_smul (a : ι → σ.Q) {c : σ.Q} (hc : c ≠ 0) :
    ∀ᶠ i in σ.U, affineHeight_1 (fun j => σ.rep ((c • a) j) i) = affineHeight_1 fun j => σ.rep (a j) i :=
  ((eventually_all.2 fun j => σ.submodule_limit_model_mul c (a j)).and (σ.eventually_rep_eq_zero c)).mono fun _ h =>
    (congrArg affineHeight_1 (funext h.1)).trans (affine_height_smul _ (mt h.2.1 hc))
theorem torsion_update_identity (a : ι → σ.Q) {c : σ.Q} (hc : c ≠ 0) : σ.recursive_weight_bound (c • a) = σ.recursive_weight_bound a := σ.filter_value_congr (σ.eventually_affine_height_smul a hc)
theorem product_weight_eq_add {ι' : Type} [Fintype ι'] {a : ι → σ.Q} {b : ι' → σ.Q} (ha : a ≠ 0) (hb : b ≠ 0) :
    σ.recursive_weight_bound (fun p : ι × ι' => a p.1 * b p.2) = σ.recursive_weight_bound a + σ.recursive_weight_bound b := by
  rw [recursive_weight_bound, σ.filter_value_congr (((eventually_all.2 fun p : ι × ι' => σ.submodule_limit_model_mul (a p.1) (b p.2)).and ((σ.eventually_ne_zero_of_meromorphic_germ ha).and
    (σ.eventually_ne_zero_of_meromorphic_germ hb))).mono fun _ h => (congrArg affineHeight_1 (funext h.1)).trans (affine_height_tensor h.2.1 h.2.2)), recursive_weight_bound, recursive_weight_bound, padic_limit_eq_of_congruent, padic_limit_eq_of_congruent, padic_limit_eq_of_congruent,
    ← weight_add_2]
  simp only [ofReal_add (affine_height_nonneg_2 _) (affine_height_nonneg_2 _)]
theorem recursive_weight_const_eq_zero (c : σ.Q) : σ.recursive_weight_bound (fun _ : ι => c) = 0 := by simp [recursive_weight_bound, uniform_bound_of_projective_generators, affine_height_const]
section
variable {Ω : Type} [Field Ω] (O : ValuationSubring Ω) (a : ι → Ω)
theorem valuation_le_sup_coordinate (i : ι) : O.valuation (a i) ≤ sup_coordinate_valuation O a := Finset.le_sup (f := fun i => O.valuation (a i)) (Finset.mem_univ i)
theorem sup_coordinate_valuation_attained : ∃ o : Option ι, sup_coordinate_valuation O a = O.valuation (o.elim 0 a) := by
  rcases isEmpty_or_nonempty ι with _ | _
  · exact ⟨none, by simp [sup_coordinate_valuation]; rfl⟩
  obtain ⟨j, -, hj⟩ := Finset.exists_mem_eq_sup Finset.univ Finset.univ_nonempty fun i => O.valuation (a i)
  exact ⟨some j, hj⟩
theorem map_sup_coordinate_valuation_le (f : O.ValueGroup → O.ValueGroup) (pair_eq_code_of_equality : f 0 = 0) {d} (h : ∀ i, f (O.valuation (a i)) ≤ d) :
    f (sup_coordinate_valuation O a) ≤ d := by
  obtain ⟨_ | j, e⟩ := sup_coordinate_valuation_attained O a <;> rw [e]
  exacts [by simp [pair_eq_code_of_equality], h j]
theorem sup_coordinate_valuation_smul (g : Ω) (a : ι → Ω) : sup_coordinate_valuation O (g • a) = O.valuation g * sup_coordinate_valuation O a :=
  le_antisymm (Finset.sup_le fun i _ => (map_mul _ g (a i)).trans_le (mul_le_mul_right (valuation_le_sup_coordinate O a i) _))
    (map_sup_coordinate_valuation_le O a _ (mul_zero _) fun i => (map_mul _ g (a i)).ge.trans (valuation_le_sup_coordinate O (g • a) i))
end
theorem affine_height_scaling (b : ι → σ.Q) (n : ℕ) : ∃ (ι' : Type) (_ : Fintype ι') (b' : ι' → σ.Q), (∀ O, sup_coordinate_valuation O b' = sup_coordinate_valuation O b ^ n) ∧
    (b ≠ 0 → b' ≠ 0) ∧ ∀ᶠ i in σ.U, affineHeight_1 (fun j => σ.rep (b' j) i) = n * affineHeight_1 fun j => σ.rep (b j) i := by
  rcases eq_or_ne n 0 with rfl | h
  · exact ⟨Unit, inferInstance, fun _ => 1, fun O => by simp [sup_coordinate_valuation], fun _ e => one_ne_zero (congrFun e ()),
      .of_forall fun i => by simp [affine_height_const]⟩
  refine ⟨ι, inferInstance, fun j => b j ^ n, fun O => le_antisymm (Finset.sup_le fun i _ => (map_pow _ _ _).trans_le
    (pow_le_pow_left' (valuation_le_sup_coordinate O b i) n)) (map_sup_coordinate_valuation_le O b (· ^ n) (zero_pow h) fun i => (map_pow _ _ _).ge.trans
      (valuation_le_sup_coordinate O (fun j => b j ^ n) i)), fun h0 e => h0 (funext fun j => eq_zero_of_pow_eq_zero (congrFun e j)),
    (eventually_all.2 fun j => σ.submodule_limit_model_pow (b j) n).mono fun i e => (congrArg affineHeight_1 (funext e)).trans (affine_height_pow _ n)⟩

theorem exists_valuation_subring_of_bounds (B : ℕ → σ.I → base_field → Prop) (h1 : ∀ N N', ∃ M, ∀ i a b, B N i a → B N' i b → B M i (a * b) ∧ B M i (a + b))
    (h2 : ∀ i a, B 1 i a ∨ B 1 i a⁻¹) (h3 : ∀ c, ∃ N, ∀ i, B N i c) : ∃ O : ValuationSubring σ.Q, Over base_field O ∧ ∀ x y, y ≠ 0 →
      (O.valuation x ≤ O.valuation y ↔ ∃ N, ∀ᶠ i in σ.U, B N i (σ.rep x i / σ.rep y i)) := by
  let A : Subalgebra base_field σ.Q :=
    { carrier := {a | ∃ N, ∀ᶠ i in σ.U, B N i (σ.rep a i)}
      mul_mem' := fun {a b} ⟨N, h⟩ ⟨N', h'⟩ => (h1 N N').imp fun M e => ((σ.submodule_limit_model_mul a b).and (h.and h')).mono fun i h =>
        h.1 ▸ (e i _ _ h.2.1 h.2.2).1
      add_mem' := fun {a b} ⟨N, h⟩ ⟨N', h'⟩ => (h1 N N').imp fun M e => ((σ.submodule_limit_model_add a b).and (h.and h')).mono fun i h =>
        h.1 ▸ (e i _ _ h.2.1 h.2.2).2
      algebraMap_mem' := fun c => (h3 c).imp fun N e => (σ.submodule_limit_of_constant c).mono fun i h => h.symm ▸ e i }
  refine ⟨.ofSubring A.toSubring fun a => (Ultrafilter.eventually_or.1 ((σ.submodule_limit_model_inv_1 a).mono fun i h =>
    (h ▸ h2 i _ : B 1 i (σ.rep a i) ∨ B 1 i (σ.rep a⁻¹ i)))).imp (fun h => ⟨1, h⟩) fun h => ⟨1, h⟩, A.algebraMap_mem,
    fun x y hy => ?_⟩
  rw [← div_le_one₀ (zero_lt_iff.2 ((map_ne_zero _).2 hy)), ← map_div₀, ValuationSubring.valuation_le_one_iff]
  refine exists_congr fun N => eventually_congr (((σ.submodule_limit_model_mul x y⁻¹).and (σ.submodule_limit_model_inv_1 y)).mono fun i h => ?_)
  rw [div_eq_mul_inv, h.1, h.2, div_eq_mul_inv]
theorem valuation_le_iff_eventually_scaled (q : σ.I → local_approximation_bound) : ∃ O : ValuationSubring σ.Q, Over base_field O ∧ ∀ x y, O.valuation x ≤ O.valuation y ↔
    ∃ N : ℕ, 0 < N ∧ ∀ᶠ i in σ.U, (q i).v N * (q i).v (σ.rep x i) ≤ (q i).v (σ.rep y i) := by
  obtain ⟨O, h1, h2⟩ := σ.exists_valuation_subring_of_bounds (fun N i a => 0 < N ∧ (N : base_field) * a ∈ (q i).1) (fun N N' => ⟨N * N', fun i a b h h' =>
    ⟨⟨mul_pos h.1 h'.1, by convert mul_mem h.2 h'.2 using 1; push_cast; ring⟩, mul_pos h.1 h'.1, by
      convert add_mem (mul_mem (_root_.natCast_mem _ N') h.2) (mul_mem (_root_.natCast_mem _ N) h'.2) using 1; push_cast; ring⟩⟩)
    (fun i a => by simpa using (q i).1.mem_or_inv_mem a) fun c => (exists_local_integral_of_valuation_mem c).imp fun N h i => ⟨h.1, h.2 _⟩
  refine ⟨O, h1, fun x y => ?_⟩
  rcases eq_or_ne y 0 with rfl | hy
  · rw [map_zero, le_zero_iff, map_eq_zero]
    refine ⟨fun e => ⟨1, one_pos, by simp [e]⟩, fun ⟨N, hN, h⟩ => ?_⟩
    obtain ⟨i, a, b, c⟩ := (h.and (σ.zero_section_action.and (σ.eventually_rep_eq_zero x))).exists
    exact c.1 (by simpa [b, hN.ne'] using a)
  refine (h2 x y hy).trans (exists_congr fun N => ?_)
  rw [eventually_and, eventually_const]
  refine and_congr_right' (eventually_congr ((σ.eventually_rep_eq_zero y).mono fun i h => ?_))
  rw [← ValuationSubring.valuation_le_one_iff, ← mul_div_assoc, map_div₀, map_mul,
    div_le_one₀ (zero_lt_iff.2 ((map_ne_zero _).2 (mt h.1 hy)))]
theorem eventually_valuation_le_nat_mul (v : σ.I → NumberField.InfinitePlace base_field) : ∃ O : ValuationSubring σ.Q, Over base_field O ∧ ∀ x y,
    O.valuation x ≤ O.valuation y ↔ ∃ N : ℕ, ∀ᶠ i in σ.U, v i (σ.rep x i) ≤ N * v i (σ.rep y i) := by
  obtain ⟨O, h1, h2⟩ := σ.exists_valuation_subring_of_bounds (fun N i a => v i a ≤ N) (fun N N' => ⟨N * N' + (N + N'), fun i a b h h' => by
      push_cast
      exact ⟨(map_mul _ _ _).trans_le ((mul_le_mul h h' (apply_nonneg _ _) N.cast_nonneg).trans
        (le_add_of_nonneg_right (by positivity))), ((v i).1.add_le a b).trans ((add_le_add h h').trans
          (le_add_of_nonneg_left (by positivity)))⟩⟩)
    (fun i a => by
      rw [map_inv₀, Nat.cast_one]
      exact (le_total _ _).imp_right inv_le_one_of_one_le₀) fun c => by
      obtain ⟨C, hC⟩ := (Set.finite_range fun w : NumberField.InfinitePlace (translated_modular_norm.gen fun _ : Unit => c).F =>
        w ⟨c, translated_modular_norm.coordinate_mem_generated_field (fun _ => c) ()⟩).bddAbove
      exact ⟨⌈C⌉₊, fun i => (hC ⟨(v i).comap (algebraMap _ base_field), rfl⟩).trans (Nat.le_ceil C)⟩
  refine ⟨O, h1, fun x y => ?_⟩
  rcases eq_or_ne y 0 with rfl | hy
  · rw [map_zero, le_zero_iff, map_eq_zero]
    refine ⟨fun e => ⟨1, by simp [e]⟩, fun ⟨N, h⟩ => ?_⟩
    obtain ⟨i, a, b, c⟩ := (h.and (σ.zero_section_action.and (σ.eventually_rep_eq_zero x))).exists
    rw [b, map_zero, mul_zero] at a
    exact c.1 (not_not.1 fun e => (NumberField.InfinitePlace.pos_iff.2 e).not_ge a)
  refine (h2 x y hy).trans (exists_congr fun N => eventually_congr ((σ.eventually_rep_eq_zero y).mono fun i h => ?_))
  rw [map_div₀, div_le_iff₀ (NumberField.InfinitePlace.pos_iff.2 (mt h.1 hy))]
theorem eventually_uniform_bound_of_section_bounds {X : Type} (Ψ : ℕ → σ.I → X → Prop) (hm : ∀ N N' i x, N ∣ N' → 0 < N' → Ψ N i x → Ψ N' i x)
    (h : ∀ x : σ.I → X, ∃ N, 0 < N ∧ ∀ᶠ i in σ.U, Ψ N i (x i)) : ∃ N, 0 < N ∧ ∀ᶠ i in σ.U, ∀ x, Ψ N i x := by
  by_contra e
  obtain ⟨x, hx⟩ := σ.exists_rational_shift_diagonal (fun n i x => ¬ Ψ n.factorial i x) (fun n n' i x l => mt (hm _ _ i x
    (Nat.factorial_dvd_factorial l) n'.factorial_pos)) fun n =>
      (Ultrafilter.eventually_not.2 fun h => e ⟨_, n.factorial_pos, h⟩).mono fun i => not_forall.1
  obtain ⟨N, hN, h⟩ := h x
  obtain ⟨i, a, b⟩ := (h.and (hx N)).exists
  exact b (hm _ _ _ _ (Nat.dvd_factorial hN le_rfl) N.factorial_pos a)
theorem eventually_uniform_bound_of_pointwise_bounds (Ψ : ℕ → σ.I → ι → Prop) (hm : ∀ N N' i x, N ∣ N' → 0 < N' → Ψ N i x → Ψ N' i x)
    (h : ∀ j, ∃ N, 0 < N ∧ ∀ᶠ i in σ.U, Ψ N i j) : ∃ N, 0 < N ∧ ∀ᶠ i in σ.U, ∀ x, Ψ N i x := by
  choose N h0 h using h
  have p := Finset.prod_pos (s := Finset.univ) fun j _ => h0 j
  exact ⟨_, p, eventually_all.2 fun j => (h j).mono fun i => hm _ _ _ _ (Finset.dvd_prod_of_mem N (Finset.mem_univ j)) p⟩
theorem transfer {ι' B : Type} [Fintype ι'] [Fintype B] (a : ι → σ.Q) (b : ι' → σ.Q) (x : B → σ.Q)
    (h : ∀ O : ValuationSubring σ.Q, Over base_field O → ∃ β, sup_coordinate_valuation O a ≤ O.valuation (x β) * sup_coordinate_valuation O b) :
    ∃ N : ℕ, 0 < N ∧ ∀ᶠ i in σ.U, (∀ v : NumberField.InfinitePlace base_field, ∃ β,
      ⨆ j, v (σ.rep (a j) i) ≤ N * (v (σ.rep (x β) i) * ⨆ j, v (σ.rep (b j) i))) ∧ ∀ O : local_approximation_bound, ∃ β,
        O.v N * sup_coordinate_valuation O.1 (fun j => σ.rep (a j) i) ≤ O.v (σ.rep (x β) i) * sup_coordinate_valuation O.1 fun j => σ.rep (b j) i := by
  have matrix_coordinate_polynomial_of_nondegenerate : ∀ (O : local_approximation_bound) {N N' : ℕ} {s t}, N ∣ N' → O.v N * s ≤ t → O.v N' * s ≤ t := fun O N _ s t ⟨k, e⟩ l => by
    rw [e, Nat.cast_mul, map_mul, mul_right_comm]
    exact (mul_le_of_le_one_right' ((O.1.valuation_le_one_iff _).2 (natCast_mem _ k))).trans l
  have m768693 : ∀ {N N' : ℕ} {s t : ℝ}, N ≤ N' → 0 ≤ t → s ≤ N * t → s ≤ N' * t := fun d p l =>
    l.trans (mul_le_mul_of_nonneg_right (Nat.cast_le.2 d) p)
  have nn : ∀ (v : NumberField.InfinitePlace base_field) c (y : ι' → base_field), 0 ≤ v c * ⨆ j, v (y j) := fun v c y =>
    mul_nonneg (apply_nonneg _ _) (Real.iSup_nonneg fun _ => apply_nonneg _ _)
  have h' : ∀ O, Over base_field O → ∃ (β : B) (o : Option ι'), ∀ j, O.valuation (a j) ≤ O.valuation (x β * o.elim 0 b) :=
    fun O hO => (h O hO).imp fun β l => (sup_coordinate_valuation_attained O b).imp fun o e j => (valuation_le_sup_coordinate O a j).trans (by rwa [map_mul, ← e])
  obtain ⟨N, hN, h1⟩ := σ.eventually_uniform_bound_of_section_bounds (fun N i (v : NumberField.InfinitePlace base_field) => ∃ β,
      ⨆ j, v (σ.rep (a j) i) ≤ N * (v (σ.rep (x β) i) * ⨆ j, v (σ.rep (b j) i)))
    (fun N N' i v d p => Exists.imp fun β => m768693 (Nat.le_of_dvd p d) (nn _ _ _)) fun v => by
      obtain ⟨O, hO, e⟩ := σ.eventually_valuation_le_nat_mul v
      obtain ⟨β, o, l⟩ := h' O hO
      refine (σ.eventually_uniform_bound_of_pointwise_bounds (fun N i j => v i (σ.rep (a j) i) ≤ N * v i (σ.rep (x β * o.elim 0 b) i))
        (fun N N' i v d p => m768693 (Nat.le_of_dvd p d) (apply_nonneg _ _)) fun j => ((e _ _).1 (l j)).elim fun N q =>
          ⟨N + 1, N.succ_pos, q.mono fun i => m768693 N.le_succ (apply_nonneg _ _)⟩).imp fun N => And.imp_right fun q => ?_
      filter_upwards [q, σ.submodule_limit_model_mul (x β) (o.elim 0 b), σ.zero_section_action] with i q e1 e0
      refine ⟨β, Real.iSup_le (fun j => (q j).trans (mul_le_mul_of_nonneg_left ?_ N.cast_nonneg))
        (mul_nonneg N.cast_nonneg (nn _ _ _))⟩
      rw [e1, map_mul]
      rcases o with _ | j
      · simpa [e0] using nn _ _ _
      · exact mul_le_mul_of_nonneg_left (le_ciSup (f := fun j => v i (σ.rep (b j) i)) (Finite.bddAbove_range _) j)
          (apply_nonneg _ _)
  obtain ⟨N', hN', h2⟩ := σ.eventually_uniform_bound_of_section_bounds (fun N i (O : local_approximation_bound) => ∃ β,
      O.v N * sup_coordinate_valuation O.1 (fun j => σ.rep (a j) i) ≤ O.v (σ.rep (x β) i) * sup_coordinate_valuation O.1 fun j => σ.rep (b j) i)
    (fun N N' i O d _ => Exists.imp fun β => matrix_coordinate_polynomial_of_nondegenerate O d) fun v => by
      obtain ⟨O, hO, e⟩ := σ.valuation_le_iff_eventually_scaled v
      obtain ⟨β, o, l⟩ := h' O hO
      refine (σ.eventually_uniform_bound_of_pointwise_bounds (fun N i j => (v i).v N * (v i).v (σ.rep (a j) i) ≤ (v i).v (σ.rep (x β * o.elim 0 b) i))
        (fun N N' i _ d _ => matrix_coordinate_polynomial_of_nondegenerate _ d) fun j => (e _ _).1 (l j)).imp fun N => And.imp_right fun q => ?_
      filter_upwards [q, σ.submodule_limit_model_mul (x β) (o.elim 0 b), σ.zero_section_action] with i q e1 e0
      refine ⟨β, map_sup_coordinate_valuation_le _ _ _ (mul_zero _) fun j => (q j).trans ?_⟩
      rw [e1, map_mul]
      rcases o with _ | j
      · simp [e0]
      · exact mul_le_mul_right (valuation_le_sup_coordinate _ (fun j => σ.rep (b j) i) j) _
  exact ⟨N * N', mul_pos hN hN', (h1.and h2).mono fun i q => ⟨fun v => (q.1 v).imp fun β =>
    m768693 (Nat.le_mul_of_pos_right N hN') (nn _ _ _), fun O => (q.2 O).imp fun β => matrix_coordinate_polynomial_of_nondegenerate O (dvd_mul_left N' N)⟩⟩
theorem exists_eventual_valuation_bound {ι' : Type} [Fintype ι'] (a : ι → σ.Q) (b : ι' → σ.Q) (ha : a ≠ 0) (p q : ℕ) {g : σ.Q} (hg : g ≠ 0)
    (h : ∀ O : ValuationSubring σ.Q, Over base_field O → O.valuation g * sup_coordinate_valuation O a ^ p ≤ sup_coordinate_valuation O b ^ q) :
    ∃ C : ℝ, ∀ᶠ i in σ.U, p * affineHeight_1 (fun j => σ.rep (a j) i) ≤ q * affineHeight_1 (fun j => σ.rep (b j) i) + C := by
  obtain ⟨τ, _, a', a1, a2, a3⟩ := σ.affine_height_scaling a p
  obtain ⟨τ', _, b', evr_100, -, def_100⟩ := σ.affine_height_scaling b q
  obtain ⟨N, hN, ht⟩ := σ.transfer (g • a') b' (fun _ : Unit => 1) fun O hO =>
    ⟨(), by rw [sup_coordinate_valuation_smul, a1, evr_100, map_one, one_mul]; exact h O hO⟩
  refine ⟨2 * Real.log N, ?_⟩
  filter_upwards [ht, a3, def_100, σ.eventually_affine_height_smul a' hg, σ.eventually_ne_zero_of_meromorphic_germ (smul_ne_zero hg (a2 ha)), σ.exists_submodule_limit_model_1] with i t e1 e2 spe_100 n finite_prime_condition_of_max_valuation_diff
  have := infinite_place_power_estimate (b := fun j => σ.rep (b' j) i) n unit_log_bound 0 0 N hN (by simpa only [finite_prime_condition_of_max_valuation_diff, pow_zero] using t.1)
    (by simpa only [finite_prime_condition_of_max_valuation_diff, pow_zero] using t.2)
  simp only [Nat.cast_zero, zero_mul, add_zero] at this
  rwa [ofReal_le_ofReal_iff (add_nonneg (affine_height_nonneg_2 _) (by positivity)), spe_100, e1, e2] at this
theorem weight_le_of_valuation_le {ι' : Type} [Fintype ι'] (a : ι → σ.Q) (b : ι' → σ.Q) (ha : a ≠ 0) (p q : ℕ) {g : σ.Q} (hg : g ≠ 0)
    (h : ∀ O : ValuationSubring σ.Q, Over base_field O → O.valuation g * sup_coordinate_valuation O a ^ p ≤ sup_coordinate_valuation O b ^ q) :
    p * σ.recursive_weight_bound a ≤ q * σ.recursive_weight_bound b := (σ.exists_eventual_valuation_bound a b ha p q hg h).elim fun _ h => by
  have := σ.filter_weight_le_of_eventually_le p.cast_nonneg q.cast_nonneg h
  rwa [ofReal_natCast, ofReal_natCast] at this

section
variable {σ} {Ω : Type} [Field Ω] [Algebra base_field Ω] (e : σ.WittCoordinateLift Ω)
theorem WittCoordinateLift.val_eq_hom (a : e.O) : e.val a = e.φ a := dif_pos a.2
theorem WittCoordinateLift.residue_congr_mul {a b : Ω} (ha : a ∈ e.O) (hb : b ∈ e.O) : e.val (a * b) = e.val a * e.val b :=
  (e.val_eq_hom (⟨a, ha⟩ * ⟨b, hb⟩)).trans ((map_mul _ _ _).trans (by rw [← e.val_eq_hom, ← e.val_eq_hom]))
theorem WittCoordinateLift.has_value_at_add {a b : Ω} (ha : a ∈ e.O) (hb : b ∈ e.O) : e.val (a + b) = e.val a + e.val b :=
  (e.val_eq_hom (⟨a, ha⟩ + ⟨b, hb⟩)).trans ((map_add _ _ _).trans (by rw [← e.val_eq_hom, ← e.val_eq_hom]))
theorem WittCoordinateLift.valuation_bound_of_curve_expansion {a : Ω} (ha : a ∈ e.O) (n : ℕ) : e.val (a ^ n) = e.val a ^ n :=
  (e.val_eq_hom (⟨a, ha⟩ ^ n)).trans ((map_pow _ _ _).trans (by rw [← e.val_eq_hom]))
theorem WittCoordinateLift.constant_mem_and_eval (c : base_field) : e.val (algebraMap base_field Ω c) = algebraMap base_field σ.Q c :=
  (e.val_eq_hom ⟨_, e.exists_level_compatible_map c⟩).trans (e.const c)
theorem WittCoordinateLift.eval_denominator_ne_zero {a : Ω} (ha : a ∈ e.O) : e.val a ≠ 0 ↔ e.O.valuation a = 1 := by
  rw [e.val_eq_hom ⟨a, ha⟩, Ne, e.ker, not_lt]
  exact ⟨((e.O.valuation_le_one_iff a).2 ha).antisymm, Eq.ge⟩
theorem WittCoordinateLift.map_inv_of_mem {b : Ω} (h : e.O.valuation b = 1) : b⁻¹ ∈ e.O ∧ e.val b⁻¹ = (e.val b)⁻¹ := by
  have m : b⁻¹ ∈ e.O := (e.O.valuation_le_one_iff _).1 (by rw [map_inv₀, h, inv_one])
  refine ⟨m, eq_inv_of_mul_eq_one_left ?_⟩
  rw [← e.residue_congr_mul m ((e.O.valuation_le_one_iff _).1 h.le), inv_mul_cancel₀ ((map_ne_zero _).1 (h.trans_ne one_ne_zero))]
  exact (e.val_eq_hom 1).trans (map_one _)
theorem WittCoordinateLift.valuation_residue_compatibility {a b : Ω} (ha : a ∈ e.O) (hb : b ∈ e.O) (c : base_field) : e.val (a + b) = e.val a + e.val b ∧
    e.val (a * b) = e.val a * e.val b ∧ e.val (c • a) = algebraMap base_field σ.Q c * e.val a ∧ (e.val a ≠ 0 ↔ e.O.valuation a = 1) ∧
    ∀ n : ℤ, e.O.valuation b = 1 → a * b ^ n ∈ e.O ∧ e.val (a * b ^ n) = e.val a * e.val b ^ n := by
  refine ⟨e.has_value_at_add ha hb, e.residue_congr_mul ha hb, by rw [Algebra.smul_def, e.residue_congr_mul (e.exists_level_compatible_map c) ha, e.constant_mem_and_eval], e.eval_denominator_ne_zero ha,
    fun n h => ?_⟩
  obtain ⟨m, q⟩ := e.map_inv_of_mem h
  obtain ⟨n, rfl | rfl⟩ := n.eq_nat_or_neg
  · rw [zpow_natCast, zpow_natCast, e.residue_congr_mul ha (pow_mem hb n), e.valuation_bound_of_curve_expansion hb]
    exact ⟨mul_mem ha (pow_mem hb n), rfl⟩
  · rw [zpow_neg, zpow_neg, zpow_natCast, zpow_natCast, ← inv_pow, ← inv_pow, e.residue_congr_mul ha (pow_mem m n), e.valuation_bound_of_curve_expansion m, q]
    exact ⟨mul_mem ha (pow_mem m n), rfl⟩
theorem WittCoordinateLift.place_aeval {τ : Type} {y : τ → Ω} (hy : ∀ i, y i ∈ e.O) (P : MvPolynomial τ base_field) :
    aeval y P ∈ e.O ∧ e.val (aeval y P) = aeval (e.val ∘ y) P := by
  induction P using MvPolynomial.induction_on with
  | C c => rw [aeval_C, aeval_C]; exact ⟨e.exists_level_compatible_map c, e.constant_mem_and_eval c⟩
  | add p q hp hq => rw [map_add, map_add, e.has_value_at_add hp.1 hq.1, hp.2, hq.2]; exact ⟨add_mem hp.1 hq.1, rfl⟩
  | mul_X p j hp => rw [map_mul, map_mul, aeval_X, aeval_X, e.residue_congr_mul hp.1 (hy j), hp.2]; exact ⟨mul_mem hp.1 (hy j), rfl⟩
theorem WittCoordinateLift.exists_group_hom_of_mul_on_points (E : IntermediateField base_field Ω) (h : ∀ a ∈ E, a ∈ e.O) :
    ∃ ψ : E →ₐ[base_field] σ.Q, ∀ a : E, ψ a = e.val a := ⟨⟨e.φ.comp ((algebraMap E Ω).codRestrict e.O fun a => h a a.2), e.const⟩,
    fun a => (e.val_eq_hom ⟨a, h a a.2⟩).symm⟩
theorem WittCoordinateLift.comp (O : ValuationSubring σ.Q) (hO : Over base_field O) : ∃ O' : ValuationSubring Ω, Over base_field O' ∧
    ∀ a b, a ∈ e.O → e.O.valuation b = 1 →
      (O'.valuation a ≤ O'.valuation b ↔ O.valuation (e.val a) ≤ O.valuation (e.val b)) := by
  have m : ∀ a, a ∈ (O.toSubring.comap e.φ).map e.O.subtype ↔ a ∈ e.O ∧ e.val a ∈ O := fun a =>
    ⟨fun ⟨b, h1, h2⟩ => h2 ▸ ⟨b.2, (e.val_eq_hom b).symm ▸ h1⟩, fun h => ⟨⟨a, h.1⟩, (e.val_eq_hom ⟨a, h.1⟩ ▸ h.2 :), rfl⟩⟩
  have t : ∀ a ∈ e.O, (a ∈ e.O ∧ e.val a ∈ O) ∨ (a⁻¹ ∈ e.O ∧ e.val a⁻¹ ∈ O) := fun a ha => by
    by_cases h : e.val a = 0
    · exact .inl ⟨ha, h ▸ zero_mem O⟩
    obtain ⟨h1, h2⟩ := e.map_inv_of_mem ((e.eval_denominator_ne_zero ha).1 h)
    exact (O.mem_or_inv_mem _).imp (And.intro ha) fun q => ⟨h1, h2 ▸ q⟩
  refine ⟨.ofSubring ((O.toSubring.comap e.φ).map e.O.subtype) fun a => ?_, fun c => (m _).2 ⟨e.exists_level_compatible_map c, e.constant_mem_and_eval c ▸ hO c⟩,
    fun a b ha hb => ?_⟩
  · rw [m, m]
    exact (e.O.mem_or_inv_mem a).elim (t a) fun h => by simpa only [inv_inv] using (t _ h).symm
  · obtain ⟨h1, h2⟩ := e.map_inv_of_mem hb
    rw [← div_le_one₀ (zero_lt_iff.2 ((map_ne_zero _).2 ((map_ne_zero _).1 (hb.trans_ne one_ne_zero)))), ← map_div₀,
      ← div_le_one₀ (zero_lt_iff.2 ((map_ne_zero _).2 ((e.eval_denominator_ne_zero ((e.O.valuation_le_one_iff _).1 hb.le)).2 hb))), ← map_div₀,
      ValuationSubring.valuation_le_one_iff, ValuationSubring.valuation_le_one_iff, div_eq_mul_inv, div_eq_mul_inv, ← h2,
      ← e.residue_congr_mul ha h1]
    exact (m _).trans (and_iff_right (mul_mem ha h1))
end
end RationalUltrascale

end
end ValuedFieldExtensions_6
