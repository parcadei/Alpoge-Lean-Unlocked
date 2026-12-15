import P.ExistsUniformValuationBoundOfIsAlgebra_M86628
import P.AlgebraicRelationOfCofiniteSpecializat_M74198

noncomputable section
namespace w_arith.ValueGroupArithmetic
open Classical w_arith.PolyValuations w_arith.BaseValGeom

variable (K : Type) {F : Type} [NormedField K] [Field F] [Algebra K F] (t : F) [AttainedValuationBound K t]
local notation "ι" => algebraMap K F

def hom_200 : complex_function_subalgebra K t := ⟨t, local_value_parameter_le_one⟩
variable {K t} in
def PeriodGrowthBounds (g : complex_function_subalgebra K t) : Prop := ∃ c : K, (g : F) = ι c

structure CompatibleValuationFamily where
  V : Type
  root : V
  κ : V → Type
  exists_bounded_conjugate_fields : ∀ x, Field (κ x)
  G : ∀ x, GradedFractionGenerators (κ x)
  ρ : ∀ x, complex_function_subalgebra K t →+* κ x
  ker : ∀ g : complex_function_subalgebra K t, exists_fixed_tripotent_of_idempotent K t g < 1 ↔ ∀ x, ρ x g = 0
  period_lt_one_of_vanishing : ∀ g : complex_function_subalgebra K t, PeriodGrowthBounds g → ∀ x, ρ x g = 0 → exists_fixed_tripotent_of_idempotent K t g < 1
  mem_valuation_subring_of_is_algebraic : ∀ x z, z ∈ (G x).C ↔ ∃ g, PeriodGrowthBounds g ∧ z = ρ x g
  residue_difference_mem : ∀ x, ρ x (hom_200 K t) ∉ (G x).C
  Adj : complex_function_subalgebra K t → (Σ x, (G x).D) → (Σ x, (G x).D) → Prop
  adj : ∀ m e e', Adj m e e' → ∀ f ∈ [e, e'], (G f.1).v f.2 (ρ f.1 m) = max 1 ((G f.1).v f.2 (ρ f.1 (hom_200 K t)))
  conn : ∀ x, Relation.ReflTransGen (fun y z => ∃ m d d', Adj m ⟨y, d⟩ ⟨z, d'⟩) root x
attribute [instance] CompatibleValuationFamily.exists_bounded_conjugate_fields

variable {K t}
theorem PeriodGrowthBounds.add {f g : complex_function_subalgebra K t} (a : PeriodGrowthBounds f) (b : PeriodGrowthBounds g) : PeriodGrowthBounds (f + g) := by
  obtain ⟨c, a⟩ := a; obtain ⟨d, b⟩ := b; exact ⟨c + d, by simp [a, b]⟩
theorem PeriodGrowthBounds.fg_adjoin_and_is_transcendence_basis {f g : complex_function_subalgebra K t} (a : PeriodGrowthBounds f) (b : PeriodGrowthBounds g) : PeriodGrowthBounds (f - g) := by
  obtain ⟨c, a⟩ := a; obtain ⟨d, b⟩ := b; exact ⟨c - d, by simp [a, b]⟩
theorem PeriodGrowthBounds.mul {f g : complex_function_subalgebra K t} (a : PeriodGrowthBounds f) (b : PeriodGrowthBounds g) : PeriodGrowthBounds (f * g) := by
  obtain ⟨c, a⟩ := a; obtain ⟨d, b⟩ := b; exact ⟨c * d, by simp [a, b]⟩
theorem PeriodGrowthBounds.pow {f : complex_function_subalgebra K t} (a : PeriodGrowthBounds f) (n : ℕ) : PeriodGrowthBounds (f ^ n) := by
  obtain ⟨c, a⟩ := a; exact ⟨c ^ n, by simp [a]⟩
theorem PeriodGrowthBounds.tendsto_of_flat_valuation_transfer : PeriodGrowthBounds (1 : complex_function_subalgebra K t) := ⟨1, by simp⟩

namespace CompatibleValuationFamily
variable (R : CompatibleValuationFamily K t)
abbrev T (x : R.V) : R.κ x := R.ρ x (hom_200 K t)
def Num_100 (k : ℕ) (y : ∀ x, R.κ x) : Prop := (∀ x, (R.G x).H (R.T x) k (y x)) ∧
  ∀ m e e', R.Adj m e e' → ∃ g, PeriodGrowthBounds g ∧ ∀ f ∈ [e, e'], (R.G f.1).v f.2 (y f.1 / R.ρ f.1 m ^ k - R.ρ f.1 g) < 1
variable {R} {j k : ℕ} {y z : ∀ x, R.κ x}
theorem block_mem_lie_algebra_iff {g : complex_function_subalgebra K t} (a : PeriodGrowthBounds g) (x : R.V) : R.ρ x g ∈ (R.G x).C := (R.mem_valuation_subring_of_is_algebraic x _).2 ⟨g, a, rfl⟩
theorem eventually_transfer_to_alg_closed_fields {g : complex_function_subalgebra K t} (a : PeriodGrowthBounds g) {x : R.V} (h : R.ρ x g = 0) (x' : R.V) : R.ρ x' g = 0 :=
  (R.ker g).1 (R.period_lt_one_of_vanishing g a x h) x'
theorem Num_100.common_zero_iff_of_span_eq {g : complex_function_subalgebra K t} (a : PeriodGrowthBounds g) : R.Num_100 0 fun x => R.ρ x g :=
  ⟨fun x => GradedFractionGenerators.H.block_mem_lie_algebra_iff (block_mem_lie_algebra_iff a x), fun _ _ _ _ => ⟨g, a, fun _ _ => by simp⟩⟩
theorem Num_100.congr (a : R.Num_100 k y) (h : ∀ x, z x = y x) : R.Num_100 k z := by rwa [funext h]
theorem Num_100.add (a : R.Num_100 k y) (b : R.Num_100 k z) : R.Num_100 k fun x => y x + z x := by
  refine ⟨fun x => by simpa using (a.1 x).add (b.1 x), fun m e e' h => ?_⟩
  obtain ⟨g, hg, a⟩ := a.2 m e e' h
  obtain ⟨g', hg', b⟩ := b.2 m e e' h
  refine ⟨_, hg.add hg', fun f hf => ?_⟩
  convert Valuation.map_add_lt _ (a f hf) (b f hf) using 2
  rw [map_add]; ring
theorem Num_100.mul (a : R.Num_100 j y) (b : R.Num_100 k z) : R.Num_100 (j + k) fun x => y x * z x := by
  refine ⟨fun x => (a.1 x).mul (b.1 x), fun m e e' h => ?_⟩
  obtain ⟨g, hg, a⟩ := a.2 m e e' h
  obtain ⟨g', hg', b⟩ := b.2 m e e' h
  refine ⟨_, hg.mul hg', fun f hf => ?_⟩
  have c1 := (R.G f.1).const f.2 _ (block_mem_lie_algebra_iff hg f.1)
  have c2 := Valuation.map_add_le _ (b f hf).le ((R.G f.1).const f.2 _ (block_mem_lie_algebra_iff hg' f.1))
  have curve_point_vanishing_of_fiber_hypotheses := mul_lt_one_of_lt_of_le (a f hf) c2
  have integer_ring_criterion_of_saturation := mul_lt_one_of_lt_of_le (b f hf) c1
  rw [← map_mul] at curve_point_vanishing_of_fiber_hypotheses integer_ring_criterion_of_saturation
  convert Valuation.map_add_lt _ curve_point_vanishing_of_fiber_hypotheses integer_ring_criterion_of_saturation using 2
  rw [map_mul, pow_add, ← div_mul_div_comm]; ring
theorem Num_100.pow (a : R.Num_100 j y) (n : ℕ) : R.Num_100 (j * n) fun x => y x ^ n := by
  induction n with
  | zero => exact (Num_100.common_zero_iff_of_span_eq PeriodGrowthBounds.tendsto_of_flat_valuation_transfer).congr fun x => by simp
  | succ n ih => exact (ih.mul a).congr fun x => pow_succ _ _
theorem Num_100.up (o : R.Num_100 1 fun _ => 1) (a : R.Num_100 j y) (h : j ≤ k) : R.Num_100 k y := by
  obtain ⟨n, rfl⟩ := Nat.exists_eq_add_of_le h
  have := a.mul (o.pow n)
  rw [one_mul] at this
  exact this.congr fun x => by simp
theorem Num_100.add' (o : R.Num_100 1 fun _ => 1) (a : R.Num_100 j y) (b : R.Num_100 k z) :
    R.Num_100 (max j k) fun x => y x + z x := (Num_100.up o a (le_max_left _ _)).add (Num_100.up o b (le_max_right _ _))
theorem annihilate_creation_prod_of_vanish {x : R.V} {c : R.κ x} (hc : c ∈ (R.G x).C) {d : (R.G x).D} (h : (R.G x).v d c < 1) : c = 0 := by
  by_contra h0; exact h.ne (GradedFractionGenerators.exists_adjoin_coeffs_of_valuation_cover hc h0 d)
theorem frobenius_scaling_of_pow_mem_subring {κ : Type} [Field κ] (G : GradedFractionGenerators κ) (n : ℕ) : ∀ a b : κ, a ^ 2 ^ n = b ^ 2 ^ n → a = b := by
  induction n with
  | zero => intro a b h; simpa using h
  | succ n ih => intro a b h; rw [pow_succ, pow_mul, pow_mul] at h; exact ih a b (G.eq_of_sq_eq_1 h)
theorem flat_bound_of_surjective_tests {c : ∀ x, R.κ x} (hc : ∀ x, c x ∈ (R.G x).C)
    (h : ∀ x d, ∃ k n y, R.Num_100 k y ∧ R.Num_100 k (fun x => c x ^ 2 ^ n * y x) ∧
      (R.G x).v d (y x) = max 1 ((R.G x).v d (R.T x)) ^ k) : ∃ g, PeriodGrowthBounds g ∧ ∀ x, c x = R.ρ x g := by
  obtain ⟨a, ha, e0⟩ := (R.mem_valuation_subring_of_is_algebraic _ _).1 (hc R.root)
  refine ⟨a, ha, fun x => ?_⟩
  induction R.conn x with
  | refl => exact e0
  | @tail x x' _ s ih =>
    obtain ⟨m, d, d', s⟩ := s
    obtain ⟨k, n, y, h1, h2, h3⟩ := h x d
    obtain ⟨g, hg, a1⟩ := h1.2 m _ _ s
    obtain ⟨g', hg', a2⟩ := h2.2 m _ _ s
    have key : ∀ f ∈ [(⟨x, d⟩ : Σ x, (R.G x).D), ⟨x', d'⟩], c f.1 ^ 2 ^ n * R.ρ f.1 g - R.ρ f.1 g' = 0 := fun f hf => by
      have b := (R.G f.1).C.pow_mem (hc f.1) (2 ^ n)
      refine annihilate_creation_prod_of_vanish (sub_mem (mul_mem b (block_mem_lie_algebra_iff hg _)) (block_mem_lie_algebra_iff hg' _)) (d := f.2) ?_
      have curve_point_vanishing_of_fiber_hypotheses := mul_lt_one_of_lt_of_le (a1 f hf) ((R.G f.1).const f.2 _ b)
      rw [← map_mul] at curve_point_vanishing_of_fiber_hypotheses
      convert Valuation.map_sub_lt _ (a2 f hf) curve_point_vanishing_of_fiber_hypotheses using 2
      ring
    have n0 : R.ρ x' g ≠ 0 := fun z => by
      have b := a1 ⟨x, d⟩ (by simp)
      have b' := R.adj m _ _ s ⟨x, d⟩ (by simp)
      simp only at b b'
      rw [eventually_transfer_to_alg_closed_fields hg z x, sub_zero, map_div₀, map_pow, b', h3,
        div_self (pow_ne_zero _ (zero_lt_one.trans_le (le_max_left _ _)).ne')] at b
      exact b.false
    have shifted_commutator_sandwich_eq_zero := key ⟨x, d⟩ (by simp)
    have mul_106 := key ⟨x', d'⟩ (by simp)
    simp only at shifted_commutator_sandwich_eq_zero mul_106
    have ad_mul_vec_eq_inclusion_mul_ad_mul_projection := eventually_transfer_to_alg_closed_fields (((ha.pow (2 ^ n)).mul hg).fg_adjoin_and_is_transcendence_basis hg') (x := x) (by rw [map_sub, map_mul, map_pow, ← ih, shifted_commutator_sandwich_eq_zero]) x'
    rw [map_sub, map_mul, map_pow] at ad_mul_vec_eq_inclusion_mul_ad_mul_projection
    exact frobenius_scaling_of_pow_mem_subring (R.G x') n _ _ (mul_right_cancel₀ n0 (by linear_combination mul_106 - ad_mul_vec_eq_inclusion_mul_ad_mul_projection))
variable (o : R.Num_100 1 fun _ => 1) (submodule_estimate_of_analytic_bounds : R.Num_100 1 R.T) {c : ∀ x, R.κ x} (hc : ∀ x, c x ∈ (R.G x).C)
include o submodule_estimate_of_analytic_bounds hc
theorem exists_periodic_realization (m n : ℕ) (a : R.Num_100 j fun x => c x ^ 2 ^ m) (b : R.Num_100 k fun x => c x ^ 2 ^ n * R.T x ^ k) :
    ∃ g, PeriodGrowthBounds g ∧ ∀ x, c x = R.ρ x g := flat_bound_of_surjective_tests hc fun x d => by
  rcases le_total ((R.G x).v d (R.T x)) 1 with h | h
  · exact ⟨j, m, fun _ => 1, by simpa using o.pow j, a.congr fun x => mul_one _, by simp [max_eq_left h]⟩
  · exact ⟨k, n, _, by simpa using submodule_estimate_of_analytic_bounds.pow k, b, by simp [max_eq_right h]⟩
theorem exists_period_growth_bound (m n : ℕ) (hy : R.Num_100 j y) (h1 : ∀ x d, (R.G x).v d (1 + R.T x) < 1 → (R.G x).v d (y x) = 1)
    (a : R.Num_100 j fun x => c x ^ 2 ^ m * y x) (b : R.Num_100 k fun x => c x ^ 2 ^ n * (1 + R.T x) ^ k) :
    ∃ g, PeriodGrowthBounds g ∧ ∀ x, c x = R.ρ x g := flat_bound_of_surjective_tests hc fun x d => by
  rcases lt_or_ge ((R.G x).v d (1 + R.T x)) 1 with h | h
  · have : (R.G x).v d (R.T x) ≤ 1 := by simpa using Valuation.map_sub_le _ h.le (map_one ((R.G x).v d)).le
    exact ⟨j, m, y, hy, a, by simp [max_eq_left this, h1 x d h]⟩
  · refine ⟨k, n, _, by simpa using (o.add submodule_estimate_of_analytic_bounds).pow k, b, ?_⟩
    rw [map_pow]; congr 1
    refine le_antisymm (by simpa using ((R.G x).v d).map_add 1 (R.T x)) (max_le h ?_)
    simpa using Valuation.map_sub_le _ le_rfl ((map_one ((R.G x).v d)).le.trans h)
end CompatibleValuationFamily

macro "g_of_lefschetz_and_symmetric_operators" o:term : tactic => `(tactic| ((apply CompatibleValuationFamily.Num_100.up $o); (focus (repeat' with_reducible first | assumption | exact CompatibleValuationFamily.Num_100.common_zero_iff_of_span_eq (by assumption) | apply CompatibleValuationFamily.Num_100.add' $o | apply CompatibleValuationFamily.Num_100.mul | apply CompatibleValuationFamily.Num_100.pow)); decide))

variable {D : Derivation K F F} (Φ : Frame D t)
theorem Frame.le (x : Φ.V) (g : complex_function_subalgebra K t) : (Φ.S x).wei_121 g ≤ 1 := integral_iff_all_valuations_le_one.1 g.2 _ (Φ.pow_dvd_of_mem_sup_span x)
omit [AttainedValuationBound K t] in
theorem Frame.nonproportional_of_distinct_unit_residues (x : Φ.V) (c : K) : 1 ≤ (Φ.S x).wei_121 (t - ι c) := by
  have := (Φ.pow_dvd_of_mem_sup_span x).2 (Polynomial.X - Polynomial.C c)
  rw [map_sub, Polynomial.aeval_X, Polynomial.aeval_C] at this
  rw [this]
  refine le_trans ?_ (Finset.le_sup (b := 1) (by simp))
  simp
theorem Frame.affine_height_le_of_pullback_vanishes (x : Φ.V) : (Φ.S x).wei_121 t = 1 := le_antisymm (Φ.le x (hom_200 K t)) (by simpa using Φ.nonproportional_of_distinct_unit_residues x 0)
theorem Frame.supported_monomial_degree_bound (x : Φ.V) {m : F} (h : m ∈ ({1, t} : Set F)) : (Φ.S x).wei_121 m = 1 := by
  rcases h with rfl | h
  · simp
  · rw [h]; exact Φ.affine_height_le_of_pullback_vanishes x
def Frame.dist_le_of_rare_residue_error (o : Φ.Num_100 1 fun _ => 1) : CompatibleValuationFamily K t where
  V := Φ.V
  root := Φ.root
  κ x := complex_embedding_condition (Φ.S x)
  exists_bounded_conjugate_fields _ := inferInstance
  G x := toGradedFractionGenerators (Φ.empty_set_condition x)
  ρ x := { toFun g := derivation_residue_set (Φ.S x) g
           map_one' := residue_action_one
           map_mul' a b := derivation_residue_set_mul (Φ.le x a) (Φ.le x b)
           map_zero' := residue_eq_zero_of_weight_lt_one (by simp)
           map_add' a b := derivation_residue_set_add (Φ.le x a) (Φ.le x b) }
  ker g := ⟨fun h x => residue_eq_zero_of_weight_lt_one (sup_lt_one_iff_all_lt_one.1 h _ (Φ.pow_dvd_of_mem_sup_span x)), fun h => sup_lt_one_iff_all_lt_one.2 fun w hw => by
    obtain ⟨x, hx⟩ := Φ.exists_theta_mem_mul_with_smul_identity w hw
    exact hx.lt_one_iff_lt_one.1 ((residue_eq_zero_iff_lt_one (Φ.le x g)).1 (h x))⟩
  period_lt_one_of_vanishing := by
    rintro g ⟨c, hc⟩ x h
    have := (residue_eq_zero_iff_lt_one (Φ.le x g)).1 h
    rw [hc] at this ⊢
    rw [map_of_real_one_add_ad]
    exact lt_of_not_ge fun b => this.not_ge (by simpa using ((Φ.pow_dvd_of_mem_sup_span x).1 1 c).2 (by simpa using b))
  mem_valuation_subring_of_is_algebraic x z := ⟨fun ⟨c, h, e⟩ => ⟨⟨ι c, (map_of_real_one_add_ad c).le.trans (by simpa using ((Φ.pow_dvd_of_mem_sup_span x).1 c 1).1 (by simpa using h))⟩,
    ⟨c, rfl⟩, e.symm⟩, fun ⟨g, ⟨c, hc⟩, e⟩ => ⟨c, hc ▸ Φ.le x g, by rw [e, ← hc]; rfl⟩⟩
  residue_difference_mem x := fun ⟨c, h, e⟩ => (Φ.nonproportional_of_distinct_unit_residues x c).not_gt ((mem_residue_set_iff_conjugate (Φ.affine_height_le_of_pullback_vanishes x).le h).1 e.symm)
  Adj m e e' := Φ.Adj e e' ∧ (m : F) ∈ ({1, t} : Set F) ∧ (Φ.S e.1).w e.2 m = max 1 ((Φ.S e.1).w e.2 t)
  adj m e e' h f hf := by
    show elliptic_quotient_parameter f.2 (derivation_residue_set _ m) = max 1 (elliptic_quotient_parameter f.2 (derivation_residue_set _ t))
    refine (residue_parameter_eq_weight (S := Φ.S f.1) f.2 (Φ.supported_monomial_degree_bound f.1 h.2.1)).trans
      (Eq.trans ?_ (congrArg (max 1) (residue_parameter_eq_weight (S := Φ.S f.1) f.2 (Φ.affine_height_le_of_pullback_vanishes f.1)).symm))
    rcases List.mem_pair.1 hf with rfl | rfl
    · exact h.2.2
    · exact (o.2 _ _ h.1 _ h.2.1 h.2.2).1
  conn x := by
    induction Φ.conn x with
    | refl => exact .refl
    | @tail y z _ s ih =>
      obtain ⟨d, d', h⟩ := s
      refine ih.tail ?_
      rcases le_total ((Φ.S y).w d t) 1 with a | a
      · exact ⟨1, d, d', h, Or.inl rfl, (map_one ((Φ.S y).w d)).trans (max_eq_left a).symm⟩
      · exact ⟨hom_200 K t, d, d', h, Or.inr rfl, (max_eq_right a).symm⟩
variable {Φ}
theorem Frame.Num_100.le {k : ℕ} {Y : Φ.V → F} (a : Φ.Num_100 k Y) (x : Φ.V) : (Φ.S x).wei_121 (Y x) ≤ 1 := by
  by_cases h : Nonempty (Φ.S x).Dir
  · obtain ⟨d⟩ := h
    rcases le_total ((Φ.S x).w d t) 1 with b | b
    · simpa using optional_place_transition_le (Φ.S x) (h := 1) d (by simpa [max_eq_left b] using a.1 x d)
    · simpa [Φ.affine_height_le_of_pullback_vanishes] using optional_place_transition_le (Φ.S x) (h := t ^ k) d (by simpa [max_eq_right b] using a.1 x d)
  · obtain ⟨c, hc⟩ := (Φ.S x).regular t fun d => (h ⟨d⟩).elim
    exact ((Φ.nonproportional_of_distinct_unit_residues x c).not_gt hc).elim
theorem Frame.Num_100.dist_le_of_rare_residue_error (o : Φ.Num_100 1 fun _ => 1) {k : ℕ} {Y : Φ.V → F} (a : Φ.Num_100 k Y) :
    (Φ.dist_le_of_rare_residue_error o).Num_100 k fun x => derivation_residue_set (Φ.S x) (Y x) := by
  refine ⟨fun x d => ?_, fun m e e' h => ?_⟩
  · exact ((residue_parameter_le_value (S := Φ.S x) d (a.le x)).trans (a.1 x d)).trans_eq
      (congrArg (fun z => max 1 z ^ k) (residue_parameter_eq_weight (S := Φ.S x) d (Φ.affine_height_le_of_pullback_vanishes x)).symm)
  · obtain ⟨-, c, h1, h2⟩ := a.2 _ _ h.1 _ h.2.1 h.2.2
    have q : ∀ x, (Φ.S x).wei_121 (Y x / (m : F) ^ k) ≤ 1 := fun x => by
      rw [map_div₀, map_pow, Φ.supported_monomial_degree_bound x h.2.1, one_pow, div_one]; exact a.le x
    have hc : (Φ.S e.1).wei_121 (ι c) ≤ 1 := by
      have b := (optional_place_transition_le (Φ.S e.1) (h := 1) e.2 (h1.le.trans (map_one _).ge)).trans (map_one _).le
      exact (congrArg (Φ.S e.1).wei_121 (sub_sub_cancel _ _).symm).trans_le (Valuation.map_sub_le _ (q e.1) b)
    let g : complex_function_subalgebra K t := ⟨ι c, (map_of_real_one_add_ad c).le.trans (by simpa using ((Φ.pow_dvd_of_mem_sup_span e.1).1 c 1).1 (by simpa using hc))⟩
    refine ⟨g, ⟨c, rfl⟩, fun f hf => ?_⟩
    have m0 : (m : F) ^ k ≠ 0 := pow_ne_zero _ fun z => by simpa [z] using Φ.supported_monomial_degree_bound f.1 h.2.1
    have m1 : (Φ.dist_le_of_rare_residue_error o).ρ f.1 m ≠ 0 := fun z => ((residue_eq_zero_iff_lt_one (Φ.le f.1 m)).1 z).ne (Φ.supported_monomial_degree_bound f.1 h.2.1)
    have e0 : derivation_residue_set (Φ.S f.1) ((m : F) ^ k) = derivation_residue_set (Φ.S f.1) m ^ k := map_pow ((Φ.dist_le_of_rare_residue_error o).ρ f.1) m k
    have e1 : derivation_residue_set (Φ.S f.1) (Y f.1) / derivation_residue_set (Φ.S f.1) m ^ k - derivation_residue_set (Φ.S f.1) (ι c) =
        derivation_residue_set (Φ.S f.1) (Y f.1 / (m : F) ^ k - ι c) := by
      have dot_product_singleton_words : derivation_residue_set (Φ.S f.1) m ≠ 0 := m1
      have hc' : (Φ.S f.1).wei_121 (ι c) ≤ 1 := Φ.le f.1 g
      have hm : (Φ.S f.1).wei_121 ((m : F) ^ k) ≤ 1 := Φ.le f.1 (m ^ k)
      rw [residue_sub (q f.1) hc', sub_left_inj, div_eq_iff (pow_ne_zero _ dot_product_singleton_words), ← e0, ← derivation_residue_set_mul (q f.1) hm,
        div_mul_cancel₀ _ m0]
    refine (congrArg (elliptic_quotient_parameter (S := Φ.S f.1) f.2) e1).trans_lt ?_
    refine (residue_parameter_le_value (S := Φ.S f.1) f.2 (Valuation.map_sub_le _ (q f.1) (Φ.le f.1 g))).trans_lt ?_
    rcases List.mem_pair.1 hf with rfl | rfl
    · exact h1
    · exact h2

end w_arith.ValueGroupArithmetic
