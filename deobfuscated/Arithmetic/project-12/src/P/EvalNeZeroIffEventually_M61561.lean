import P.NormalizedMinorEqDivSquare_M29773
import P.FiberRelationsTransform_M49265
import P.FinitePrefixPermutation_M81749
import P.WeightEqOfOrderZero_M83519
import P.IntegralFieldRealizationNormOfCoords_M61979

noncomputable section
namespace w_arith.ValueGroupArithmetic
open Classical w_arith.PolyValuations w_arith.BaseValGeom

def h_arg_14255.finite_orbit_condition : Prop := ∀ (K F : Type) [NormedField K] [IsUltrametricDist K] [IsAlgClosed K] [CharZero K]
  [Field F] [Algebra K F] (D : Derivation K F F) (S : DirectionalValuationData 2 K F D) (b : Fin 4 → F) (X L : Γ) (com_109 : K),
  ExtValProp.Com_101 D b → LocalBasisConditions K S.wei_121 → Nonempty S.Dir → ExtValProp.Flat S b X → ExtValProp.analytic_local_section_condition_1 S b L →
  S.wei_121 (algebraMap K F com_109) = L → ∃ c : K, ‖c‖ = 1 ∧ local_tuple_condition D b com_109 c S.wei_121 ∧ ∀ d, local_tuple_condition D b com_109 c (S.w d)

theorem finite_bounded_multi_indices {F : Type} [Field F] (N : ℕ) (L : List F) : (bounded_multi_indices N L).Finite := by
  refine ((Set.Finite.pi' fun _ : Fin L.length => Set.finite_Icc (-(N : ℤ)) N).image
    fun e => ∏ i, L.get i ^ e i).subset ?_
  rintro g ⟨e, he, rfl⟩
  exact ⟨e, fun i => abs_le.1 (he i), rfl⟩

section
variable {K F : Type} [Field K] [Field F] [Algebra K F] {D : Derivation K F F} {B : Set F} {T T' : (F → F) → Set F}
theorem finite_adapted_coordinates_1 (a : Fin 4 → F) : (ExtValProp.exists_valuation_adapted_coordinates D a).Finite := by
  refine (Set.finite_iUnion fun q : Fin 4 × Fin 4 => Set.toFinite
    ({a q.1, a q.1 ^ 8 + a q.2 ^ 8, a q.1 ^ 8 - a q.2 ^ 8, exi_101 D a q.1 q.2} : Set F)).subset ?_
  rintro g ⟨i, j, h⟩
  exact Set.mem_iUnion.2 ⟨(i, j), h⟩
def restrict_complex (C : Complex 2 K F D B T) (h : ∀ δ, T' δ ⊆ T δ) : Complex 2 K F D B T' where
  V := C.V
  finite := C.finite
  root := C.root
  S := C.S
  Edge := C.Edge
  symm := C.symm
  kinds x d := (C.kinds x d).imp id (Or.imp id fun ⟨n, hn, u, a1, a2, a3, le_one_sub_inv_mul, iterate_two_pow_le_ack⟩ =>
    ⟨n, hn, u, a1, a2, a3, le_one_sub_inv_mul, fun g hg => iterate_two_pow_le_ack g (h _ hg)⟩)
  edge e e' he := ⟨(C.edge e e' he).1, (C.edge e e' he).2.imp fun _ b => ⟨b.1, fun g hg => b.2 g (h _ hg)⟩⟩
  conn := C.conn
def restrict_complex_core {C : Complex 2 K F D B T} (c : Core C) (h : ∀ δ, T' δ ⊆ T δ) : Core (restrict_complex C h) where
  core := c.core
  up := c.up
  mul_eq_map_inv_of_inv_eq := c.mul_eq_map_inv_of_inv_eq
  height := c.height
  side := c.side
  full := c.full
  marks u hu hg := by
    obtain ⟨x, d, m⟩ := c.marks u hu hg
    exact ⟨x, d, fun g hg => m.1 g (h _ hg), m.2⟩
theorem eq_of_valuation_sub_lt_one (C : Complex 2 K F D B T) (k : K) (h : ∀ δ, algebraMap K F k ∈ T δ) (x : C.V) :
    (C.S x).wei_121 (algebraMap K F k) = (C.S C.root).wei_121 (algebraMap K F k) := by
  induction C.conn x with
  | refl => rfl
  | @tail y z _ s ih =>
    obtain ⟨d, d', s⟩ := s
    obtain ⟨len, -, b⟩ := (C.edge _ _ s).2
    have evr_100 : eta_100 ((C.S z).w d' (algebraMap K F k)) = eta_100 ((C.S y).w d (algebraMap K F k)) -
      len * sum_109 ((C.S y).w d (algebraMap K F k)) := (b _ (h _)).2.1
    rw [(C.S y).const, Int.cast_zero, mul_zero, sub_zero, (C.S y).size, (C.S z).size] at evr_100
    rw [← ih]
    rcases eq_or_ne (algebraMap K F k) 0 with e | e
    · simp [e]
    · have c1 := (C.S z).wei_121.ne_zero_iff.2 e
      have curve_point_vanishing_of_fiber_hypotheses := (C.S y).wei_121.ne_zero_iff.2 e
      exact le_antisymm ((weight_le_of_valuation_le c1 curve_point_vanishing_of_fiber_hypotheses).2 (Or.inr ⟨evr_100, by rw [(C.S y).sum_compl_eq_zero_1, (C.S z).sum_compl_eq_zero_1]⟩))
        ((weight_le_of_valuation_le curve_point_vanishing_of_fiber_hypotheses c1).2 (Or.inr ⟨evr_100.symm, by rw [(C.S y).sum_compl_eq_zero_1, (C.S z).sum_compl_eq_zero_1]⟩))
def PolynomialExpressionBound (D : Derivation K F F) (b : Fin 4 → F) (k : K) (w : Valuation F Γ) : Prop :=
  (∀ i j, w (exi_101 D b i j) ≤ w (algebraMap K F k * b 3 ^ 2)) ∧ ∃ i j, w (algebraMap K F k * b 3 ^ 2) ≤ w (exi_101 D b i j)
variable {b : Fin 4 → F} {k : K} {w w' : Valuation F Γ}
theorem PolynomialExpressionBound.option_equiv_marked_label (h : PolynomialExpressionBound D b k w) (e : w'.IsEquiv w) : PolynomialExpressionBound D b k w' :=
  ⟨fun i j => (e _ _).2 (h.1 i j), h.2.imp fun _ z => z.imp fun _ z => (e _ _).2 z⟩
theorem PolynomialExpressionBound.f670928 (h : PolynomialExpressionBound D b k w) (h0 : b 3 ≠ 0) (h3 : w (b 3) = n746359 w b) : f670928 D w b = w (algebraMap K F k) := by
  obtain ⟨h1, i, j, h2⟩ := h
  rw [PolyValuations.f670928, ← h3, div_eq_iff (pow_ne_zero 2 (w.ne_zero_iff.2 h0)), ← map_pow, ← map_mul]
  exact le_antisymm (Finset.sup_le fun q _ => h1 q.1 q.2) (h2.trans
    (Finset.le_sup (f := fun q : Fin 4 × Fin 4 => w (exi_101 D b q.1 q.2)) (Finset.mem_univ (i, j))))
theorem PolynomialExpressionBound.eval_ne_zero_iff_eventually (h : PolynomialExpressionBound D b k w) (s : ExtValProp.Com_101 D b) : k ≠ 0 := by
  rintro rfl
  exact s.mat_109 0 1 (by decide) (by simpa using h.1 0 1)
theorem exists_polynomial_expression_bound_1 (S : DirectionalValuationData 2 K F D) (h0 : b 3 ≠ 0) : ∃ k, PolynomialExpressionBound D b k S.wei_121 := by
  obtain ⟨⟨i, j⟩, h⟩ := Finite.exists_max fun q : Fin 4 × Fin 4 => S.wei_121 (exi_101 D b q.1 q.2)
  obtain ⟨k, hk⟩ := S.scale (exi_101 D b i j / b 3 ^ 2)
  rw [map_div₀, div_eq_iff (S.wei_121.ne_zero_iff.2 (pow_ne_zero 2 h0)), ← map_mul] at hk
  exact ⟨k, fun i' j' => (h (i', j')).trans hk.le, i, j, hk.ge⟩
theorem valuation_entry_le_factor_mul_norm_sq (h0 : b 3 ≠ 0) (h3 : w (b 3) = n746359 w b) (i j : Fin 4) : w (exi_101 D b i j / b 3 ^ 2) ≤ f670928 D w b := by
  rw [map_div₀, map_pow, h3, PolyValuations.f670928, div_eq_mul_inv, div_eq_mul_inv]
  exact mul_le_mul' (Finset.le_sup (f := fun q : Fin 4 × Fin 4 => w (exi_101 D b q.1 q.2)) (Finset.mem_univ (i, j))) le_rfl
end

variable {K F : Type} [NormedField K] [IsUltrametricDist K] [IsAlgClosed K] [CharZero K] [Field F] [Algebra K F]
  {D : Derivation K F F}
theorem directional_lattice_spanning (p1 : h_arg_14255.scaled_corrections_mem_valuation_subring) (p2 : h_arg_14255.BinaryPolynomial_1) (S : DirectionalValuationData 2 K F D) {a : Fin 4 → F} {ζ : F} {X : Γ}
    (h_loc_17138 : ζ ^ 8 = -1) (hs : ExtValProp.Com_101 D a) (hd : Nonempty S.Dir) (hO : ∀ d, ExtValProp.LatticeSpanningWitness D (S.w d) (S.δ d) a ζ X)
    {w : Valuation F Γ} (hw : w ∈ ValuationIntegralityCriterion K (a 1 / a 3)) (he : S.wei_121.IsEquiv w) :
    S.wei_121 (a 3) = n746359 S.wei_121 a ∧ f670928 D S.wei_121 a ^ 2 = X := by
  haveI : CharZero F := (RingHom.charZero_iff (algebraMap K F).injective).1 inferInstance
  have up : ∀ d i, S.w d (a i) = n746359 (S.w d) a → S.wei_121 (a i) = n746359 S.wei_121 a := fun d i h => by
    obtain ⟨k, hk⟩ := exists_valuation_eq_sup S.wei_121 a
    exact le_antisymm (valuation_le_sup _ _ _) (hk ▸ optional_place_transition_le S d (h ▸ valuation_le_sup _ _ _))
  have positive_pairings : ∀ m, S.wei_121 (a m) ≠ n746359 S.wei_121 a → ∀ d i, i ≠ m → S.w d (a i) = n746359 (S.w d) a := fun m h d i hi => by
    have := pair_max_eq_coordinate_sup h_loc_17138 (p1 K F D _ _ a _ X (direction_weight_lt_one_1 S d ae_smul_norm_le_of_kernel_ne_zero) h_loc_17138 hs (hO d)).1 i m hi
    rcases max_choice (S.w d (a i)) (S.w d (a m)) with b | b
    · exact b.symm.trans this
    · exact (h (up d m (b.symm.trans this))).elim
  have t1 : S.wei_121 (a 1) = S.wei_121 (a 3) := by
    have := he.eq_one_iff_eq_one.2 (parameter_valuation_eq_one hw)
    rwa [map_div₀, div_eq_one_iff_eq (S.wei_121.ne_zero_iff.2 (hs.ne 3))] at this
  have h3 : S.wei_121 (a 3) = n746359 S.wei_121 a := by_contra fun h => h (t1.symm.trans (up hd.some 1 (positive_pairings 3 h _ 1 (by decide))))
  have all : ∀ m, S.wei_121 (a m) = n746359 S.wei_121 a := fun m => by_contra fun h => by
    obtain ⟨c, hc⟩ := S.regular (a 1 / a 3) fun d => by
      rw [map_div₀, positive_pairings m h d 1 (fun z => h (z ▸ t1.trans h3)), ← positive_pairings m h d 3 (fun z => h (z ▸ h3)),
        div_self ((S.w d).ne_zero_iff.2 (hs.ne 3))]
    have := hw.2 (Polynomial.X - Polynomial.C c)
    rw [map_sub, Polynomial.aeval_X, Polynomial.aeval_C] at this
    refine (he.lt_one_iff_lt_one.1 hc).not_ge ?_
    rw [this]
    refine le_trans ?_ (Finset.le_sup (b := 1) (by simp))
    simp
  obtain ⟨e, lie_bracket_eq_zero_of_ne⟩ := prime_power_window K F D S ((finite_adapted_coordinates_1 (D := D) a).toFinset.erase 0) (Finset.notMem_erase _ _) hd
  have cmp : ∀ g ∈ ExtValProp.exists_valuation_adapted_coordinates D a, S.w e g = S.wei_121 g := fun g hg => by
    rcases eq_or_ne g 0 with rfl | symmetric_shear_conjugation
    · simp
    · exact weight_eq_of_order_zero S e (lie_bracket_eq_zero_of_ne g (Finset.mem_erase.2 ⟨symmetric_shear_conjugation, (Set.Finite.mem_toFinset _).2 hg⟩))
  have c1 : ∀ i, S.w e (a i) = S.wei_121 (a i) := fun i => cmp _ ⟨i, i, Or.inl rfl⟩
  have curve_point_vanishing_of_fiber_hypotheses : n746359 (S.w e) a = n746359 S.wei_121 a := by simp only [n746359, c1]
  have integer_ring_criterion_of_saturation : ∀ i j, S.w e (exi_101 D a i j) = S.wei_121 (exi_101 D a i j) := fun i j => cmp _ ⟨i, j, Or.inr (Or.inr (Or.inr rfl))⟩
  have b := (p2 K F D _ _ a _ X (direction_weight_lt_one_1 S e ae_smul_norm_le_of_kernel_ne_zero) h_loc_17138 hs (hO e) fun i => by rw [c1, curve_point_vanishing_of_fiber_hypotheses, all]).2.1
  simp only [f670928, curve_point_vanishing_of_fiber_hypotheses, integer_ring_criterion_of_saturation] at b ⊢
  exact ⟨h3, b⟩
omit [IsUltrametricDist K] [IsAlgClosed K] in
theorem finite_family_orbit_comparison {V : Type} [Finite V] (S : V → DirectionalValuationData 2 K F D) {b : Fin 4 → F} {l : K} (W : ExtValProp.wronskian_product_span_inclusion) (hf : RegularDerivation D)
    (hc : IsCurveFunctionField K F) (s : ExtValProp.Com_101 D b) (analytic_at_of_local_condition : l ≠ 0) (hN : ∀ x, LocalBasisConditions K (S x).wei_121)
    (local_orbit_comparison : ∀ w ∈ ValuationIntegralityCriterion K (b 1 / b 3), ∃ x, (S x).wei_121.IsEquiv w)
    (h : ∀ x, (∃ w ∈ ValuationIntegralityCriterion K (b 1 / b 3), (S x).wei_121.IsEquiv w) → (S x).wei_121 (b 3) = n746359 (S x).wei_121 b ∧
      (∀ i j, (S x).wei_121 (exi_101 D b i j / b 3 ^ 2) ≤ (S x).wei_121 (algebraMap K F l)) ∧
      (S x).wei_121 (exi_101 D b 2 0 / (b 3 ^ 2 * algebraMap K F l) - b 0 / b 3 * (b 2 / b 3)) < 1) :
    ResidueDerivationData D (fun j => b j / b 3) l := by
  have le : ∀ g, (∀ x, (∃ w ∈ ValuationIntegralityCriterion K (b 1 / b 3), (S x).wei_121.IsEquiv w) → (S x).wei_121 g ≤ 1) → Le K (b 1 / b 3) g 1 :=
    fun g z => by simpa using base_valuation_of_equiv S (c := 1) hN local_orbit_comparison fun x hx => by simpa using z x hx
  refine ⟨hf, hc, generic_relations_div_last s, regular_derivation_tuple_condition hf W (generic_relations_div_last s), div_self (s.ne 3), analytic_at_of_local_condition,
    fun i j => ⟨le _ fun x hx => ?_, le _ fun x hx => ?_⟩, finite_directional_criterion S hN local_orbit_comparison fun x hx => ?_⟩
  · rw [map_div₀, div_le_one₀ (zero_lt_iff.2 ((S x).wei_121.ne_zero_iff.2 (s.ne 3))), (h x hx).1]
    exact valuation_le_sup _ _ _
  · rw [exists_coordinate_slice_degree_lt_three, normalized_minor_eq_div_square b (s.ne 3), map_div₀,
      div_le_one₀ (zero_lt_iff.2 ((S x).wei_121.ne_zero_iff.2 ((map_ne_zero _).2 analytic_at_of_local_condition)))]
    exact (h x hx).2.1 j i
  · rw [exists_coordinate_slice_degree_lt_three, normalized_minor_eq_div_square b (s.ne 3), div_div]
    exact (h x hx).2.2

theorem integer_condition_of_norm_bounds (p1 : h_arg_14255.scaled_corrections_mem_valuation_subring) (p2 : h_arg_14255.BinaryPolynomial_1) (sf : h_arg_14255.finite_orbit_condition) (finite_of_separating_valuations : h_arg_14255.valuation_norm_condition_5) (coeff_add_2 : h_arg_14255.FinitePrefixPermutation)
    (lie_generators_eq_smul : h_arg_14255.binary_form_condition_1) (sum_range_double_even_odd : h_arg_14255.polynomial_extension_condition_16) : residue_set_of_interpolation_and_comparison := by
  intro hR h_le_3895 h_loc_21030 W hP h_loc_2486 K F _ _ _ _ _ _ D a ζ h2 hζ hf hc hW hs
  haveI : CharZero F := (RingHom.charZero_iff (algebraMap K F).injective).1 inferInstance
  have h_loc_17138 : algebraMap K F ζ ^ 8 = -1 := by rw [← map_pow, hζ, map_neg, map_one]
  obtain ⟨b, hb⟩ : ∃ b : Fin 3 → Fin 4 → F, b = fun i => ExtValProp.pro_100 (algebraMap K F ζ) i a := ⟨_, rfl⟩
  have exists_subst_hom_preserving_constant : ∀ i, ExtValProp.Com_101 D (b i) := fun i => hb ▸ fiber_relations_transform h_loc_17138 (D.map_algebraMap ζ) hs i
  have exi_122 : b 0 = a := by rw [hb]; rfl
  have ms := regular_derivation_tuple_condition hf W hs
  have hk : ∀ i, ∃ k, ∃ w ∈ ValuationIntegralityCriterion K (b i 1 / b i 3), PolynomialExpressionBound D (b i) k w := fun i => by
    obtain ⟨C, ⟨c⟩, h1, -⟩ := hW {1, b i 1 / b i 3} (fun _ => {b i 1 / b i 3}) (Set.toFinite _) fun _ => Set.toFinite _
    obtain ⟨x, hx⟩ := eval_optional_coordinate.regular_parameter_criterion C c (fun x => (h1 x).2) (Or.inl rfl) (Or.inr rfl) (fun _ => rfl) fun z => by
      rw [D.leibniz_div, smul_eq_mul, smul_eq_mul, smul_eq_mul] at z
      exact (exists_subst_hom_preserving_constant i).mat_109 3 1 (by decide)
        ((mul_eq_zero.1 z).resolve_left (pow_ne_zero 2 (inv_ne_zero ((exists_subst_hom_preserving_constant i).ne 3))))
    obtain ⟨k, hk⟩ := exists_polynomial_expression_bound_1 (C.S x) ((exists_subst_hom_preserving_constant i).ne 3)
    exact ⟨k, _, hx, hk⟩
  choose k w hw hz using hk
  obtain ⟨E, even_coordinate_form, hE⟩ : ∃ E : Set F, E.Finite ∧ ∀ i j l, derivation_pair_entry D (b i) (k i) j l ∈ E ∧ b i j / b i l ∈ E ∧
      la D a j l / algebraMap K F (k 0) ∈ E ∧ algebraMap K F (k i) ∈ E :=
    ⟨_, Set.finite_iUnion fun q : Fin 3 × Fin 4 × Fin 4 => Set.toFinite ({derivation_pair_entry D (b q.1) (k q.1) q.2.1 q.2.2,
      b q.1 q.2.1 / b q.1 q.2.2, la D a q.2.1 q.2.2 / algebraMap K F (k 0), algebraMap K F (k q.1)} : Set F),
      fun i j l => ⟨Set.mem_iUnion.2 ⟨(i, j, l), Or.inl rfl⟩, Set.mem_iUnion.2 ⟨(i, j, l), Or.inr (Or.inl rfl)⟩,
        Set.mem_iUnion.2 ⟨(i, j, l), Or.inr (Or.inr (Or.inl rfl))⟩,
        Set.mem_iUnion.2 ⟨(i, j, l), Or.inr (Or.inr (Or.inr rfl))⟩⟩⟩
  obtain ⟨C, ⟨c⟩, h1, h3, h4⟩ := hW (ExtValProp.exists_valuation_adapted_coordinates D a ∪ Set.range fun q : Fin 3 × Fin 4 => b q.1 q.2)
    (fun δ => ExtValProp.valuation_monomial_lt_comparison D δ a (algebraMap K F ζ) ∪ E) ((finite_adapted_coordinates_1 a).union (Set.finite_range _))
    fun _ => (finite_bounded_multi_indices _ _).union even_coordinate_form
  haveI := C.finite
  have hN := fun x => (h1 x).2
  have local_orbit_comparison := fun i => h3 (b i 1) (Or.inr ⟨(i, 1), rfl⟩) (b i 3) (Or.inr ⟨(i, 3), rfl⟩)
  have hd : ∀ x, Nonempty (C.S x).Dir := fun x => ⟨c.up x⟩
  have ce := fun i => eq_of_valuation_sub_lt_one C (k i) fun _ => Or.inr (hE i 0 0).2.2.2
  have h_loc_3636 : ∀ x {y : K}, ‖y‖ < 1 → (C.S x).wei_121 (algebraMap K F y) < 1 := fun x y h =>
    lt_of_not_ge fun z => h.not_ge (by simpa using (hN x 1 y).1 (by simpa using z))
  have exi_200 : ∀ {x y z : K}, ‖x - y‖ < 1 → ‖y - z‖ < 1 → ‖x - z‖ < 1 := fun h h' => by
    have := (IsUltrametricDist.norm_add_le_max _ _).trans_lt (max_lt h h')
    rwa [sub_add_sub_cancel] at this
  have sub : ∀ δ, ExtValProp.valuation_monomial_lt_comparison D δ a (algebraMap K F ζ) ⊆ ExtValProp.valuation_monomial_lt_comparison D δ a (algebraMap K F ζ) ∪ E :=
    fun _ => Set.subset_union_left
  obtain ⟨X, -, hO | ⟨i, L, hF⟩⟩ := hP K F D a ζ _ (restrict_complex C sub) hζ hs ms Set.subset_union_left (restrict_complex_core c sub)
  · replace hO : ∀ x d, ExtValProp.LatticeSpanningWitness D ((C.S x).w d) ((C.S x).δ d) a (algebraMap K F ζ) X := hO
    have commuting_span_involution_bound := local_orbit_comparison 0
    have hw0 := hw 0
    have h_loc_8439 := hz 0
    have h_loc_1940 := fun j l => (hE 0 j l).2.1
    rw [exi_122] at commuting_span_involution_bound hw0 h_loc_8439 h_loc_1940
    obtain ⟨y, hy⟩ := commuting_span_involution_bound _ hw0
    have hX : ∀ x, (C.S x).wei_121 (algebraMap K F (k 0)) ^ 2 = X := fun x => by
      obtain ⟨g1, g2⟩ := directional_lattice_spanning p1 p2 (C.S y) h_loc_17138 hs (hd y) (hO y) hw0 hy
      rw [ce, ← ce 0 y, ← (h_loc_8439.option_equiv_marked_label hy).f670928 (hs.ne 3) g1, g2]
    have mv : ∀ {exists_rational_intertwiner_of_weight_vanishing extension_field : Fin 4 → K} {v : Valuation F Γ}, (∀ y : K, ‖y‖ < 1 → v (algebraMap K F y) < 1) →
        derivation_quadruple_valuation_condition D a (k 0) exists_rational_intertwiner_of_weight_vanishing v → (∀ i, ‖exists_rational_intertwiner_of_weight_vanishing i - extension_field i‖ < 1) → derivation_quadruple_valuation_condition D a (k 0) extension_field v := fun wed_100 h r i j hi hj => by
      convert Valuation.map_sub_lt _ (Valuation.map_add_lt _ (h i j hi hj) (wed_100 _ (r j))) (wed_100 _ (r i)) using 2
      simp only [map_sub]; ring
    obtain ⟨⟨exists_rational_intertwiner_of_weight_vanishing, matrix_submodule_bound_combined, t0, tendsto_coeff_sum_smul⟩, h_loc_3150⟩ := coeff_add_2 K F D _ _ C {exists_rational_intertwiner_of_weight_vanishing : Fin 4 → K // exists_rational_intertwiner_of_weight_vanishing 3 = 0 ∧ exists_rational_intertwiner_of_weight_vanishing 0 = exists_rational_intertwiner_of_weight_vanishing 1 + exists_rational_intertwiner_of_weight_vanishing 2 ∧ ∀ i, ‖exists_rational_intertwiner_of_weight_vanishing i‖ ≤ 1}
      (fun x θ => derivation_quadruple_valuation_condition D a (k 0) θ.1 (C.S x).wei_121 ∧ ∀ d, derivation_quadruple_valuation_condition D a (k 0) θ.1 ((C.S x).w d))
      (fun e θ => derivation_quadruple_valuation_condition D a (k 0) θ.1 ((C.S e.1).w e.2)) (fun θ θ' => ∀ i, ‖θ.1 i - θ'.1 i‖ < 1)
      ⟨fun _ _ => by simp, fun h i => by rw [norm_sub_rev]; exact h i, fun h h' i => exi_200 (h i) (h' i)⟩
      (fun x _ _ h r => ⟨mv (fun _ => h_loc_3636 x) h.1 r, fun d => mv (fun _ z => direction_weight_lt_one_1 _ d (h_loc_3636 x z)) (h.2 d) r⟩)
      (fun x => by
        obtain ⟨exists_rational_intertwiner_of_weight_vanishing, a1, a2, a3, le_one_sub_inv_mul, iterate_two_pow_le_ack⟩ := field_norm_condition_of_corrections p1 p2 K F D (C.S x) a ζ X (k 0) h2 hζ hs ms (hN x) (hd x) (hO x) (hX x)
        exact ⟨⟨exists_rational_intertwiner_of_weight_vanishing, a1, a2, a3⟩, ⟨le_one_sub_inv_mul, iterate_two_pow_le_ack⟩, iterate_two_pow_le_ack⟩)
      fun e e' θ θ' he s s' => sum_range_double_even_odd K F D _ _ C a (k 0) θ.1 θ'.1 e e' hs.ne h4 hN (fun _ i j => Or.inr (hE 0 i j).2.2.1)
        (fun _ i j => Or.inr (h_loc_1940 i j)) θ.2.2.2 θ'.2.2.2 θ.2.1 θ'.2.1 θ.2.2.1 θ'.2.2.1 (fun q hq => pair_max_eq_coordinate_sup h_loc_17138
          (p1 K F D _ _ a _ X (direction_weight_lt_one_1 _ e'.2 ae_smul_norm_le_of_kernel_ne_zero) h_loc_17138 hs (hO e'.1 e'.2)).1 q.1 q.2 hq) he s s'
    have go := fun x => prime_power_window_estimate p1 p2 prime_power_window K F D (C.S x) a ζ X (k 0) exists_rational_intertwiner_of_weight_vanishing h2 hζ hs ms (hN x) (hd x) (hO x) (hX x)
      matrix_submodule_bound_combined t0 tendsto_coeff_sum_smul (h_loc_3150 x).1 (h_loc_3150 x).2
    obtain ⟨v, wed_100⟩ := IsAlgClosed.exists_pow_nat_eq (exists_rational_intertwiner_of_weight_vanishing 2 / exists_rational_intertwiner_of_weight_vanishing 1) (by norm_num : 0 < 8)
    obtain ⟨g1, -, -, -, g2⟩ := go y ⟨_, hw0, hy⟩
    obtain ⟨v1, v2, -⟩ := g2 v wed_100
    refine ⟨0, k 0 * exists_rational_intertwiner_of_weight_vanishing 1, finite_family_orbit_comparison C.S W hf hc hs (mul_ne_zero (h_loc_8439.eval_ne_zero_iff_eventually hs) fun z => by simp [z] at g1) hN commuting_span_involution_bound
      fun x hx => ⟨(go x hx).2.1 3, (go x hx).2.2.1, (go x hx).2.2.2.1⟩, Or.inl ⟨v, v1, v2, ?_, ?_⟩⟩ <;> rw [v1]
    · exact finite_directional_criterion C.S hN commuting_span_involution_bound fun x hx => ((go x hx).2.2.2.2 v wed_100).2.2.1
    · exact finite_directional_criterion C.S hN commuting_span_involution_bound fun x hx => ((go x hx).2.2.2.2 v wed_100).2.2.2
  · have nonproportional_of_distinct_unit_residues := finite_of_separating_valuations K F D a ζ _ (restrict_complex C sub) X L i h2 hζ hf hc hs ms Set.subset_union_left (restrict_complex_core c sub) hN hR h_le_3895 h_loc_21030
      hF (h_loc_2486 K F D a ζ _ (restrict_complex C sub) hζ hs ms Set.subset_union_left (restrict_complex_core c sub) X i L hF)
    have e : ExtValProp.pro_100 (algebraMap K F ζ) i a = b i := by rw [hb]
    rw [e] at hF nonproportional_of_distinct_unit_residues
    replace hF : ∀ x, ExtValProp.Flat (C.S x) (b i) X ∧ ExtValProp.analytic_local_section_condition_1 (C.S x) (b i) L := hF
    have s := exists_subst_hom_preserving_constant i
    have eva_104 := fun x => (C.S x).wei_121.ne_zero_iff.2 (s.ne 3)
    have invariant_eq_prod_one_sub_sq : ∀ x, (∃ w ∈ ValuationIntegralityCriterion K (b i 1 / b i 3), (C.S x).wei_121.IsEquiv w) →
        (∀ j, (C.S x).wei_121 (b i j) = n746359 (C.S x).wei_121 (b i)) ∧ f670928 D (C.S x).wei_121 (b i) = L ∧
        (C.S x).wei_121 (b i 2 / b i 3 - 1) < 1 ∧ (C.S x).wei_121 (b i 0 / b i 3 - b i 1 / b i 3) < 1 := by
      rintro x ⟨w, hw, he⟩
      have t1 := he.eq_one_iff_eq_one.2 (parameter_valuation_eq_one hw)
      rw [map_div₀, div_eq_one_iff_eq (eva_104 x)] at t1
      obtain ⟨σ, hσ, -⟩ := (hF x).1.2.2.1.1
      obtain ⟨g1, g2⟩ := regular_eighth_power_estimate _ D _ s.ne s.eq t1 σ hσ
      have lift_compatibility_of_intertwining := (hF x).2.1
      rw [ExtValProp.derivation_embedding_entry, scaled_from_cols_weight_le, g1 0, g1 1, g1 2, g1 3, max_self, min_self, div_self (g1 3 ▸ eva_104 x), div_one] at lift_compatibility_of_intertwining
      exact ⟨g1, lift_compatibility_of_intertwining, ratio_close_of_eighth_gap _ ae_smul_norm_le_of_kernel_ne_zero s.ne s.eq g1 g2⟩
    obtain ⟨y, hy⟩ := local_orbit_comparison i _ (hw i)
    have hL : ∀ x, (C.S x).wei_121 (algebraMap K F (k i)) = L := fun x => by
      obtain ⟨g1, g2, -⟩ := invariant_eq_prod_one_sub_sq y ⟨_, hw i, hy⟩
      rw [ce, ← ce i y, ← ((hz i).option_equiv_marked_label hy).f670928 (s.ne 3) (g1 3), g2]
    obtain ⟨⟨m, m1⟩, hm⟩ := coeff_add_2 K F D _ _ C {m : K // ‖m‖ = 1} (fun x θ => local_tuple_condition D (b i) (k i) θ.1 (C.S x).wei_121)
      (fun e θ => local_tuple_condition D (b i) (k i) θ.1 ((C.S e.1).w e.2)) (fun θ θ' => ‖θ.1 - θ'.1‖ < 1)
      ⟨fun _ => by simp, fun h => by rwa [norm_sub_rev], exi_200⟩
      (fun x _ _ h r j l a1 a2 a3 le_one_sub_inv_mul => by
        convert Valuation.map_add_lt _ (h j l a1 a2 a3 le_one_sub_inv_mul) (h_loc_3636 x r) using 2
        rw [map_sub]; ring)
      (fun x => by
        obtain ⟨m, a1, a2, a3⟩ := sf K F D (C.S x) (b i) X L (k i) s (hN x) (hd x) (hF x).1 (hF x).2 (hL x)
        exact ⟨⟨m, a1⟩, a2, a3⟩)
      fun e e' θ θ' he s1 s2 => lie_generators_eq_smul K F D _ _ C (b i) (k i) θ.1 θ'.1 e e' s.ne h4 hN (fun _ j l => Or.inr (hE i j l).1)
        (fun _ j l => Or.inr (hE i j l).2.1) θ.2.le θ'.2.le he s1 s2
    have m0 : m ≠ 0 := fun z => by simp [z] at m1
    have com_109 := (hz i).eval_ne_zero_iff_eventually s
    refine ⟨i, k i * m, ?_⟩
    rw [e]
    refine ⟨finite_family_orbit_comparison C.S W hf hc s (mul_ne_zero com_109 m0) hN (local_orbit_comparison i) fun x hx => ?_,
      Or.inr ⟨⟨finite_directional_criterion C.S hN (local_orbit_comparison i) fun x hx => (invariant_eq_prod_one_sub_sq x hx).2.2.1,
        finite_directional_criterion C.S hN (local_orbit_comparison i) fun x hx => (invariant_eq_prod_one_sub_sq x hx).2.2.2⟩, nonproportional_of_distinct_unit_residues⟩⟩
    obtain ⟨g1, g2, -⟩ := invariant_eq_prod_one_sub_sq x hx
    have tez_100 : (C.S x).wei_121 (algebraMap K F m) = 1 := le_antisymm (by simpa using (hN x m 1).2 (by simp [m1]))
      (by simpa using (hN x 1 m).2 (by simp [m1]))
    have one : ∀ j, (C.S x).wei_121 (b i j / b i 3) = 1 := fun j => by rw [map_div₀, g1 j, ← g1 3, div_self (eva_104 x)]
    refine ⟨g1 3, fun j l => ?_, ?_⟩
    · rw [map_mul, map_mul, tez_100, mul_one, hL, ← g2]; exact valuation_entry_le_factor_mul_norm_sq (s.ne 3) (g1 3) j l
    · have lift_compatibility_of_intertwining := hm x 0 2 (Or.inl rfl) (Or.inl rfl) (by rw [g1 0, g1 1, max_self]) (by rw [g1 2, g1 3, max_self])
      have := s.ne 0; have := s.ne 2; have := s.ne 3
      have := (map_ne_zero (algebraMap K F)).2 com_109; have := (map_ne_zero (algebraMap K F)).2 m0
      rw [show exi_101 D (b i) 2 0 / (b i 3 ^ 2 * algebraMap K F (k i * m)) - b i 0 / b i 3 * (b i 2 / b i 3) =
        (derivation_pair_entry D (b i) (k i) 0 2 - algebraMap K F m) * (b i 0 / b i 3) * (b i 2 / b i 3) / algebraMap K F m by
          rw [derivation_pair_entry, map_mul]; field_simp, map_div₀, map_mul, map_mul, one, one, tez_100, mul_one, mul_one, div_one]
      exact lift_compatibility_of_intertwining

end w_arith.ValueGroupArithmetic
