import P.AlgebraicRelationOfCofiniteSpecializat_M74198

noncomputable section
namespace w_arith.ValueGroupArithmetic.eval_optional_coordinate
open Classical w_arith.PolyValuations w_arith.BaseValGeom w_arith.ValueGroupArithmetic

variable {K F : Type} [NormedField K] [Field F] [Algebra K F]
local notation "ι" => algebraMap K F

theorem mem_integrality_criterion_of_equiv {t : F} {w v : Valuation F Γ} (hw : w ∈ ValuationIntegralityCriterion K t) (h : v.IsEquiv w) : v ∈ ValuationIntegralityCriterion K t := by
  refine ⟨fun c c' => (h _ _).trans (hw.1 c c'), fun P => ?_⟩
  have hle : ∀ n ∈ P.support, v (ι (P.coeff n)) ≤ v (Polynomial.aeval t P) := fun n hn =>
    (h _ _).2 ((hw.2 P).symm ▸ Finset.le_sup (f := fun n => w (ι (P.coeff n))) hn)
  refine le_antisymm ?_ (Finset.sup_le hle)
  rcases P.support.eq_empty_or_nonempty with e | ne
  · rw [Polynomial.support_eq_empty.1 e]; simp
  · obtain ⟨n, hn, e⟩ := Finset.exists_mem_eq_sup _ ne fun n => w (ι (P.coeff n))
    have : v (Polynomial.aeval t P) = v (ι (P.coeff n)) := by
      have e' : w (Polynomial.aeval t P) = w (ι (P.coeff n)) := (hw.2 P).trans e
      exact le_antisymm ((h _ _).2 e'.le) ((h _ _).2 e'.ge)
    rw [this]; exact Finset.le_sup (f := fun n => v (ι (P.coeff n))) hn

variable {D : Derivation K F F} {base : Set F} {valuation_monomial_lt_comparison : (F → F) → Set F}

def valuation_vector_condition (C : Complex 2 K F D base valuation_monomial_lt_comparison) (t : F) (x : C.V) : Prop := (C.S x).wei_121 ∈ ValuationIntegralityCriterion K t

inductive SiegelGeneratorStep (C : Complex 2 K F D base valuation_monomial_lt_comparison) (t : F) : (Σ x, (C.S x).Dir) → (Σ x, (C.S x).Dir) → Prop
  | edge {e e'} : C.Edge e e' → SiegelGeneratorStep C t e e'
  | mul_eq_map_inv_of_inv_eq {z : C.V} (d d' : (C.S z).Dir) : ¬ valuation_vector_condition C t z → SiegelGeneratorStep C t ⟨z, d⟩ ⟨z, d'⟩

variable (C : Complex 2 K F D base valuation_monomial_lt_comparison) (t : F)

def point_direction_relation (e e' : Σ x : {x // valuation_vector_condition C t x}, (C.S x.1).Dir) : Prop :=
  Relation.TransGen (SiegelGeneratorStep C t) ⟨e.1.1, e.2⟩ ⟨e'.1.1, e'.2⟩

theorem edge_refl_trans_gen_symm {x y : C.V} (h : Relation.ReflTransGen (fun y z : C.V => ∃ d d', C.Edge ⟨y, d⟩ ⟨z, d'⟩) x y) :
    Relation.ReflTransGen (fun y z : C.V => ∃ d d', C.Edge ⟨y, d⟩ ⟨z, d'⟩) y x := by
  induction h with
  | refl => exact Relation.ReflTransGen.refl
  | tail _ hab ih =>
    obtain ⟨d, d', e⟩ := hab
    exact (Relation.ReflTransGen.single ⟨d', d, C.symm _ _ e⟩).trans ih

theorem complex_vertices_connected (x y : C.V) : Relation.ReflTransGen (fun y z : C.V => ∃ d d', C.Edge ⟨y, d⟩ ⟨z, d'⟩) x y :=
  (edge_refl_trans_gen_symm C (C.conn x)).trans (C.conn y)

theorem reachable_vertex_lift (x0 : {x // valuation_vector_condition C t x}) (z : C.V)
    (hz : Relation.ReflTransGen (fun y z : C.V => ∃ d d', C.Edge ⟨y, d⟩ ⟨z, d'⟩) x0.1 z) :
    (∃ h : valuation_vector_condition C t z, Relation.ReflTransGen (fun y z => ∃ d d', point_direction_relation C t ⟨y, d⟩ ⟨z, d'⟩) x0 ⟨z, h⟩) ∨
    (¬ valuation_vector_condition C t z ∧ ∃ v : {x // valuation_vector_condition C t x}, Relation.ReflTransGen (fun y z => ∃ d d', point_direction_relation C t ⟨y, d⟩ ⟨z, d'⟩) x0 v ∧
      ∃ exists_monic_division_degree_bound, ∀ d, Relation.TransGen (SiegelGeneratorStep C t) ⟨v.1, exists_monic_division_degree_bound⟩ ⟨z, d⟩) := by
  induction hz with
  | refl => exact Or.inl ⟨x0.2, Relation.ReflTransGen.refl⟩
  | @tail y z _ hyz ih =>
    obtain ⟨e1, e2, he⟩ := hyz
    rcases ih with ⟨hy, r⟩ | ⟨hy, v, r, exists_monic_division_degree_bound, p⟩
    · by_cases hz : valuation_vector_condition C t z
      · exact Or.inl ⟨hz, r.tail ⟨e1, e2, Relation.TransGen.single (SiegelGeneratorStep.edge he)⟩⟩
      · exact Or.inr ⟨hz, ⟨y, hy⟩, r, e1, fun d =>
          (Relation.TransGen.single (SiegelGeneratorStep.edge he)).tail (SiegelGeneratorStep.mul_eq_map_inv_of_inv_eq e2 d hz)⟩
    · by_cases hz : valuation_vector_condition C t z
      · exact Or.inl ⟨hz, r.tail ⟨exists_monic_division_degree_bound, e2, (p e1).tail (SiegelGeneratorStep.edge he)⟩⟩
      · exact Or.inr ⟨hz, v, r, exists_monic_division_degree_bound, fun d => ((p e1).tail (SiegelGeneratorStep.edge he)).tail (SiegelGeneratorStep.mul_eq_map_inv_of_inv_eq e2 d hz)⟩

variable {C t}
def valuation_comparison_of_linear_forms (hc : ∀ x, LevelSeven_1.direction_set_condition_1 (C.S x) ∅) (hcov : ∀ w ∈ ValuationIntegralityCriterion K t, ∃ x, (C.S x).wei_121.IsEquiv w)
    (x0 : {x // valuation_vector_condition C t x}) : Frame D t where
  V := {x // valuation_vector_condition C t x}
  finite := by haveI := C.finite; infer_instance
  root := x0
  S x := C.S x.1
  pow_dvd_of_mem_sup_span x := x.2
  exists_theta_mem_mul_with_smul_identity w hw := by
    obtain ⟨x, hx⟩ := hcov w hw
    exact ⟨⟨x, mem_integrality_criterion_of_equiv hw hx⟩, hx⟩
  empty_set_condition x := hc x.1
  Adj := point_direction_relation C t
  conn x := by
    rcases reachable_vertex_lift C t x0 x.1 (complex_vertices_connected C _ _) with ⟨h, r⟩ | ⟨h, -⟩
    · exact r
    · exact absurd x.2 h

section pow_dvd_of_mem_sup_span
variable [IsUltrametricDist K] [IsAlgClosed K]

theorem integral_field_realization_norm_of_coords (x : K) : NormedField.toAbsoluteValue K x = ‖x‖ := rfl

theorem gauss_norm_linear (r : K) :
    (Polynomial.X - Polynomial.C r).gaussNorm (NormedField.toAbsoluteValue K) 1 = max 1 ‖r‖ := by
  have c0 : (Polynomial.X - Polynomial.C r).coeff 0 = -r := by
    rw [Polynomial.coeff_sub, Polynomial.coeff_X_zero, Polynomial.coeff_C_zero, zero_sub]
  have c1 : (Polynomial.X - Polynomial.C r).coeff 1 = 1 := by
    rw [Polynomial.coeff_sub, Polynomial.coeff_X_one, Polynomial.coeff_C, if_neg one_ne_zero, sub_zero]
  have c2 : ∀ i, (Polynomial.X - Polynomial.C r).coeff (i + 2) = 0 := fun i => by
    rw [Polynomial.coeff_sub, Polynomial.coeff_X, Polynomial.coeff_C, if_neg (by omega), if_neg (by omega), sub_zero]
  refine le_antisymm ?_ (max_le ?_ ?_)
  · unfold Polynomial.gaussNorm
    split_ifs with h
    · refine Finset.sup'_le _ _ fun i _ => ?_
      match i with
      | 0 => rw [c0, integral_field_realization_norm_of_coords, norm_neg, pow_zero, mul_one]; exact le_max_right _ _
      | 1 => rw [c1, integral_field_realization_norm_of_coords, norm_one, one_pow, mul_one]; exact le_max_left _ _
      | i + 2 => rw [c2 i, integral_field_realization_norm_of_coords, norm_zero, zero_mul]; exact le_trans zero_le_one (le_max_left _ _)
    · exact le_trans zero_le_one (le_max_left _ _)
  · have := Polynomial.le_gaussNorm (v := NormedField.toAbsoluteValue K) (c := 1)
      (p := Polynomial.X - Polynomial.C r) (hc := zero_le_one) (i := 1)
    rwa [c1, integral_field_realization_norm_of_coords, norm_one, one_pow, mul_one] at this
  · have := Polynomial.le_gaussNorm (v := NormedField.toAbsoluteValue K) (c := 1)
      (p := Polynomial.X - Polynomial.C r) (hc := zero_le_one) (i := 0)
    rwa [c0, integral_field_realization_norm_of_coords, norm_neg, pow_zero, mul_one] at this

theorem exists_scalar_linear_gauss_norm (w : Valuation F Γ) (hN : LocalBasisConditions K w) {t : F} (h1 : w t = 1) (hs : ∀ c : K, ¬ w (t - ι c) < 1)
    (r : K) : ∃ m : K, ‖m‖ = max 1 ‖r‖ ∧ w (t - ι r) = w (ι m) := by
  by_cases hr : ‖r‖ ≤ 1
  · refine ⟨1, by simp [max_eq_left hr], ?_⟩
    rw [map_one, map_one]
    refine le_antisymm ((w.map_sub _ _).trans (max_le h1.le ?_)) (not_lt.1 (hs r))
    simpa using (hN r 1).2 (by simpa using hr)
  · push_neg at hr
    refine ⟨r, (max_eq_right hr.le).symm, w.map_sub_eq_of_lt_right ?_⟩
    rw [h1]
    have : ¬ w (ι r) ≤ w (ι 1) := fun h => (not_le.2 hr) (by simpa using (hN r 1).1 h)
    simpa using lt_of_not_ge this

theorem exists_scalar_polynomial_gauss_norm (w : Valuation F Γ) (hN : LocalBasisConditions K w) {t : F} (h1 : w t = 1)
    (hs : ∀ c : K, ¬ w (t - ι c) < 1) (P : Polynomial K) :
    ∃ m : K, ‖m‖ = P.gaussNorm (NormedField.toAbsoluteValue K) 1 ∧ w (Polynomial.aeval t P) = w (ι m) := by
  have hna : IsNonarchimedean (NormedField.toAbsoluteValue K) := IsUltrametricDist.isNonarchimedean_norm
  have hm : ∀ P Q : Polynomial K, (P * Q).gaussNorm (NormedField.toAbsoluteValue K) 1 =
      P.gaussNorm (NormedField.toAbsoluteValue K) 1 * Q.gaussNorm (NormedField.toAbsoluteValue K) 1 :=
    fun P Q => Polynomial.gaussNorm_mul (c := 1) (hna := hna) (hc := one_pos) (p := P) (q := Q)
  have height_bound_prod : ∀ s : Multiset K, ∃ m : K,
      ‖m‖ = (s.map fun a => Polynomial.X - Polynomial.C a).prod.gaussNorm (NormedField.toAbsoluteValue K) 1 ∧
      w (Polynomial.aeval t (s.map fun a => Polynomial.X - Polynomial.C a).prod) = w (ι m) := by
    intro s
    induction s using Multiset.induction_on with
    | empty =>
      refine ⟨1, ?_, by simp⟩
      rw [Multiset.map_zero, Multiset.prod_zero, ← map_one Polynomial.C, Polynomial.gaussNorm_C, integral_field_realization_norm_of_coords]
    | cons r s ih =>
      obtain ⟨m, hm1, par_101⟩ := ih
      obtain ⟨m', h_le_2578, h_loc_18744⟩ := exists_scalar_linear_gauss_norm w hN h1 hs r
      refine ⟨m' * m, ?_, ?_⟩
      · rw [Multiset.map_cons, Multiset.prod_cons, hm, gauss_norm_linear, norm_mul, h_le_2578, hm1]
      · simp only [Multiset.map_cons, Multiset.prod_cons, map_mul, map_sub, Polynomial.aeval_X,
          Polynomial.aeval_C]
        rw [par_101, h_loc_18744]
  obtain ⟨m, h_loc_21736, h2'⟩ := height_bound_prod P.roots
  have e := Polynomial.C_leadingCoeff_mul_prod_multiset_X_sub_C (p := P) IsAlgClosed.card_roots_eq_natDegree
  refine ⟨P.leadingCoeff * m, ?_, ?_⟩
  · conv_rhs => rw [← e]
    rw [hm, Polynomial.gaussNorm_C, integral_field_realization_norm_of_coords, norm_mul, h_loc_21736]
  · conv_lhs => rw [← e]
    simp only [map_mul, Polynomial.aeval_C]
    rw [h2']

theorem place_bound_reduction (w : Valuation F Γ) (hN : LocalBasisConditions K w) {t : F} (h1 : w t = 1)
    (hs : ∀ c : K, ¬ w (t - ι c) < 1) : w ∈ ValuationIntegralityCriterion K t := by
  refine ⟨hN, fun P => ?_⟩
  obtain ⟨m, hm, e⟩ := exists_scalar_polynomial_gauss_norm w hN h1 hs P
  rw [e]
  refine le_antisymm ?_ (Finset.sup_le fun n _ => (hN _ _).2 ?_)
  · obtain ⟨i, hi⟩ := Polynomial.exists_eq_gaussNorm (v := NormedField.toAbsoluteValue K) (c := 1) (p := P)
    rw [integral_field_realization_norm_of_coords, one_pow, mul_one] at hi
    by_cases h0 : P.coeff i = 0
    · rw [h0, norm_zero] at hi
      rw [hi, norm_eq_zero] at hm
      simp [hm]
    · refine le_trans (le_of_eq ?_) (Finset.le_sup (f := fun n => w (ι (P.coeff n)))
        (Polynomial.mem_support_iff.2 h0))
      exact le_antisymm ((hN _ _).2 (by rw [hm, hi])) ((hN _ _).2 (by rw [hm, hi]))
  · have := Polynomial.le_gaussNorm (v := NormedField.toAbsoluteValue K) (c := 1) (p := P) (hc := zero_le_one) (i := n)
    rw [integral_field_realization_norm_of_coords, one_pow, mul_one] at this
    rw [hm]; exact this
end pow_dvd_of_mem_sup_span

theorem directional_le_one_of_order_zero {S : DirectionalValuationData 2 K F D} (d : S.Dir) {g : F} (h : S.wei_121 g ≤ 1) (ho : sum_109 (S.w d g) = 0) :
    S.w d g ≤ 1 := by
  by_cases symmetric_shear_conjugation : g = 0
  · simp [symmetric_shear_conjugation]
  have hx : S.w d g ≠ 0 := (Valuation.ne_zero_iff _).2 symmetric_shear_conjugation
  have hx0 : S.wei_121 g ≠ 0 := (Valuation.ne_zero_iff _).2 symmetric_shear_conjugation
  rw [weight_le_of_valuation_le hx0 one_ne_zero] at h
  rw [weight_le_of_valuation_le hx one_ne_zero, S.size d g, ho]
  rcases h with h | ⟨h, h'⟩
  · exact Or.inl h
  · exact Or.inr ⟨h, by rwa [S.sum_compl_eq_zero_1 g] at h'⟩

theorem adjoint_compatibility_of_pos_def (S : DirectionalValuationData 2 K F D) {t : F} (commuting_matrix_polynomial_relation : ¬ (S.wei_121 t = 1 ∧ ∀ c : K, ¬ S.wei_121 (t - ι c) < 1)) :
    (∀ d, S.w d t ≤ 1) ∨ ∀ d, 1 < S.w d t := by
  rcases lt_trichotomy (S.wei_121 t) 1 with h | h | h
  · exact Or.inl fun d => (direction_weight_lt_one_1 (S := S) d h).le
  · push_neg at commuting_matrix_polynomial_relation
    obtain ⟨c, hc⟩ := commuting_matrix_polynomial_relation h
    left; intro d
    have hc1 : S.wei_121 (ι c) ≤ 1 := by
      have := S.wei_121.map_sub t (t - ι c)
      rw [sub_sub_cancel, h] at this
      exact this.trans (max_le le_rfl hc.le)
    have := (S.w d).map_add (t - ι c) (ι c)
    rw [sub_add_cancel] at this
    exact this.trans (max_le (direction_weight_lt_one_1 (S := S) d hc).le (directional_le_one_of_order_zero d hc1 (S.const d c)))
  · exact Or.inr fun d => by simpa using weight_lt_of_index_lt (S := S) d (show S.wei_121 1 < S.wei_121 t by simpa using h)

theorem exi_118 (C : Complex 2 K F D base valuation_monomial_lt_comparison) (core : Core C) {t : F} (h1 : (1 : F) ∈ base) (denominator_mul_height_le_prod : t ∈ base)
    (hT : ∀ δ, t ∈ valuation_monomial_lt_comparison δ) (hD : D t ≠ 0) :
    ∃ x, (C.S x).wei_121 t = 1 ∧ ∀ c : K, ¬ (C.S x).wei_121 (t - ι c) < 1 := by
  by_contra hno
  push_neg at hno
  have sg : ∀ x, (∀ d, (C.S x).w d t ≤ 1) ∨ ∀ d, 1 < (C.S x).w d t := fun x =>
    adjoint_compatibility_of_pos_def (C.S x) fun ⟨a, b⟩ => by obtain ⟨c, hc⟩ := hno x a; exact b c hc
  have t0 : t ≠ 0 := fun h => hD (by rw [h, map_zero])
  obtain ⟨x, d, hx⟩ := core.full t denominator_mul_height_le_prod 1 h1 (by rwa [div_one])
  obtain ⟨x', d', hx'⟩ := core.full 1 h1 t denominator_mul_height_le_prod (by
    intro h
    have := D.leibniz t (1 / t)
    rw [mul_one_div_cancel t0, D.map_one_eq_zero, h, smul_zero, zero_add, smul_eq_mul] at this
    exact hD (by simpa [t0] using this.symm))
  rw [map_one] at hx hx'
  have key : ∀ z, Relation.ReflTransGen (fun y z : C.V => ∃ d d', C.Edge ⟨y, d⟩ ⟨z, d'⟩) x z →
      ∀ d, (C.S z).w d t ≤ 1 := by
    intro z hz
    induction hz with
    | refl => exact (sg x).resolve_right fun h => lt_asymm hx (h d)
    | @tail y z _ hyz ih =>
      obtain ⟨e1, e2, he⟩ := hyz
      obtain ⟨-, len, -, hl⟩ := C.edge _ _ he
      have := (hl t (hT _)).2.2
      exact (sg z).resolve_right fun h => not_le.2 (h e2) (this.1 (ih e1))
  exact not_lt.2 (key x' (complex_vertices_connected C _ _) d') hx'

theorem regular_parameter_criterion [IsUltrametricDist K] [IsAlgClosed K] (C : Complex 2 K F D base valuation_monomial_lt_comparison) (core : Core C)
    (hN : ∀ x, LocalBasisConditions K (C.S x).wei_121) {t : F} (h1 : (1 : F) ∈ base) (denominator_mul_height_le_prod : t ∈ base) (hT : ∀ δ, t ∈ valuation_monomial_lt_comparison δ)
    (hD : D t ≠ 0) : ∃ x, valuation_vector_condition C t x := by
  obtain ⟨x, a, b⟩ := exi_118 C core h1 denominator_mul_height_le_prod hT hD
  exact ⟨x, place_bound_reduction _ (hN x) a b⟩

end w_arith.ValueGroupArithmetic.eval_optional_coordinate
