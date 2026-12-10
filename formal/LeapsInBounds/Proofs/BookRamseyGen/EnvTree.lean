module

public import LeapsInBounds.Proofs.BookRamseyGen.EnvRows

/-!
# Book Ramsey cells: the histogram enumeration with the prefix envelope at every node

The enumeration of `HistAcc` is walked as a tree of prefixes. Each node carries rows `(d, lo, al)` (`EnvRows`): the
counts of the prefix are fixed, the other degrees are open or eliminated. At a node the hinted steps (`runSteps`)
eliminate degrees or reject the whole subtree; a complete prefix is checked by the leaf test `cov`. `GoodN` says that
no completion of a node that fits its rows is a real histogram; `envGo_sound` proves it for every node the check
accepts, and `upper_of_env` closes the cell. Subtrees may be checked in separate theorems (`dlg`).
-/

@[expose] public section

namespace LeapsInBounds.Proofs.BookRamseyGen
open Finset

variable [Cell]
set_option linter.concreteInstances false

omit [Cell] in
theorem getD_lt (l : List ℕ) {i : ℕ} (h : i < l.length) : l.getD i 0 = l[i] := by
  simp [List.getD, List.getElem?_eq_getElem h]

omit [Cell] in
theorem map_range_getD {α : Type*} (g : ℕ → α) : ∀ l : List ℕ, l.map g = (List.range l.length).map (fun i => g (l.getD i 0))
  | [] => rfl
  | a :: l => by
    rw [List.length_cons, List.range_succ_eq_map, List.map_cons, List.map_cons, List.map_map, map_range_getD g l]
    simp [Function.comp]

omit [Cell] in
theorem drop_get (vals pre ds : List ℕ) (d : ℕ) (hd : vals.drop pre.length = d :: ds) :
    ∃ h : pre.length < vals.length, vals[pre.length] = d := by
  have h1 := congrArg (fun l => l[0]?) hd
  simp only [List.getElem?_drop, add_zero, List.getElem?_cons_zero] at h1
  have hlen : pre.length < vals.length := by
    have := congrArg List.length hd; simp at this; omega
  refine ⟨hlen, ?_⟩
  rw [List.getElem?_eq_getElem hlen] at h1
  exact Option.some.inj h1

/-- All classes of a histogram over `vals`, including empty ones. -/
def clsZ (vals hv : List ℕ) : List (ℤ × ℤ) :=
  (List.range vals.length).map (fun i => ((vals.getD i 0 : ℤ), (hv.getD i 0 : ℤ)))

/-- The classes of a real histogram satisfy the hypotheses of the cut lemmas. -/
theorem clsZ_facts (vals hv : List ℕ) (hvn : vals.Nodup) (G : SimpleGraph (Fin Cell.N)) [DecidableRel G.Adj]
    (hdeg : ∀ u, G.degree u ∈ vals)
    (hcount : ∀ i < vals.length, #(univ.filter (fun u => G.degree u = vals.getD i 0)) = hv.getD i 0) :
    ((clsZ vals hv).map Prod.fst).Nodup ∧ (∀ u, degR G u ∈ (clsZ vals hv).map Prod.fst) ∧
      ∀ p ∈ clsZ vals hv, ∑ u, (if degR G u = p.1 then (1 : ℤ) else 0) = p.2 := by
  have cnt : ∀ i < vals.length, ∑ u, (if degR G u = (vals.getD i 0 : ℤ) then (1 : ℤ) else 0) = (hv.getD i 0 : ℤ) := by
    intro i hi
    rw [← hcount i hi, card_filter]
    push_cast
    apply sum_congr rfl
    intro u _
    rw [degree_card]
    simp only [Nat.cast_inj]
  refine ⟨?_, fun u => ?_, fun p hp => ?_⟩
  · simp only [clsZ, List.map_map]
    apply List.Nodup.map_on _ List.nodup_range
    intro i hi j hj e
    simp only [List.mem_range] at hi hj
    simp only [Function.comp, Nat.cast_inj, getD_lt _ hi, getD_lt _ hj] at e
    exact (List.Nodup.getElem_inj_iff hvn).mp e
  · obtain ⟨i, hi, e⟩ := List.getElem_of_mem (hdeg u)
    have gd : vals.getD i 0 = G.degree u := by simp [List.getD, List.getElem?_eq_getElem hi, e]
    simp only [clsZ, List.map_map, List.mem_map, List.mem_range]
    exact ⟨i, hi, by simp only [Function.comp]; rw [gd, degree_card]⟩
  · simp only [clsZ, List.mem_map, List.mem_range] at hp
    obtain ⟨i, hi, rfl⟩ := hp
    exact cnt i hi

omit [Cell] in
/-- The class of the index `t` is the only one of its degree. -/
theorem clsZ_at (vals hv : List ℕ) (hvn : vals.Nodup) (t : ℕ) (ht : t < vals.length) (p : ℤ × ℤ)
    (hp : p ∈ clsZ vals hv) (e : p.1 = (vals.getD t 0 : ℤ)) : p.2 = (hv.getD t 0 : ℤ) := by
  simp only [clsZ, List.mem_map, List.mem_range] at hp
  obtain ⟨i, hi, rfl⟩ := hp
  simp only [Nat.cast_inj, getD_lt _ hi, getD_lt _ ht] at e
  have := (List.Nodup.getElem_inj_iff hvn).mp e
  subst this
  rfl

/-- No completion of the prefix `pre` that fits the rows `nd` is a real histogram. -/
def GoodN (vals pre : List ℕ) (nd : List Row) : Prop :=
  ∀ v ∈ enumA (vals.drop pre.length) (Cell.N - pre.sum) (dotL fN vals pre) (dotL pN vals pre) (dotL iN vals pre),
    List.Forall₂ RowFit nd (clsZ vals (pre ++ v)) → NoHist vals (pre ++ v)

/-- The children of a node: counts `k` of the next degree `d`. -/
def kidsGo (vals pre : List ℕ) (nd : List Row) (d : ℤ)
    (F : List ℕ → List Row → List (List ℕ) → Option (List (List ℕ))) :
    List ℕ → List (List ℕ) → Option (List (List ℕ))
  | [], hs => some hs
  | k :: ks, hs =>
    if prunedP vals (pre ++ [k]) || nd.any (fun r => decide (r.1 = d) && !r.2.2 && decide (r.2.1 ≠ (k : ℤ))) then
      kidsGo vals pre nd d F ks hs
    else match F (pre ++ [k]) (setD nd d k) hs with
      | none => none
      | some hs' => kidsGo vals pre nd d F ks hs'

/-- The check of the subtree below the prefix `pre` with rows `nd`; `hs` are the hints in preorder, and the nodes in
`dlg` are checked elsewhere. Returns the hints left over. -/
def envGo [QSet] (pars : List (ℤ × ℤ × ℤ)) (cov : List ℕ → List ℕ → Bool) (vals : List ℕ)
    (dlg : List (List ℕ × List Row)) :
    ℕ → List ℕ → List Row → List (List ℕ) → Option (List (List ℕ))
  | 0, _, _, _ => none
  | f + 1, pre, nd, hs =>
    if dlg.any (fun e => decide (e = (pre, nd))) then some hs else
    match runSteps pars nd (hs.headD []) with
    | (true, _) => some hs.tail
    | (false, nd') =>
      if Cell.N - pre.sum = 0 then
        (if covA (fun hv => cov hv (hs.headD [])) (vals.drop pre.length) (Cell.N - pre.sum) (dotL fN vals pre)
            (dotL pN vals pre) (dotL iN vals pre) pre.reverse then some hs.tail else none)
      else match vals.drop pre.length with
        | [] => some hs.tail
        | d :: _ => kidsGo vals pre nd' d (envGo pars cov vals dlg f) (List.range (Cell.N - pre.sum + 1)) hs.tail

theorem kidsGo_sound (vals pre : List ℕ) (nd : List Row) (d : ℤ)
    (F : List ℕ → List Row → List (List ℕ) → Option (List (List ℕ)))
    (hF : ∀ pre' nd' hs hs', F pre' nd' hs = some hs' → GoodN vals pre' nd') :
    ∀ (ks : List ℕ) (hs hs' : List (List ℕ)), kidsGo vals pre nd d F ks hs = some hs' → ∀ k ∈ ks,
      prunedP vals (pre ++ [k]) = true ∨
        nd.any (fun r => decide (r.1 = d) && !r.2.2 && decide (r.2.1 ≠ (k : ℤ))) = true ∨
        GoodN vals (pre ++ [k]) (setD nd d k)
  | [], _, _, _, k, hk => by simp at hk
  | j :: ks, hs, hs', h, k, hk => by
    simp only [kidsGo] at h
    split_ifs at h with hc
    · rcases List.mem_cons.mp hk with e | hk
      · subst e
        simp only [Bool.or_eq_true] at hc
        rcases hc with hc | hc
        · exact Or.inl hc
        · exact Or.inr (Or.inl hc)
      · exact kidsGo_sound vals pre nd d F hF ks hs hs' h k hk
    · split at h
      · simp at h
      · rename_i hs2 e2
        rcases List.mem_cons.mp hk with e | hk
        · subst e; exact Or.inr (Or.inr (hF _ _ _ _ e2))
        · exact kidsGo_sound vals pre nd d F hF ks hs2 hs' h k hk

omit [Cell] in
theorem dotL_nil (g : ℕ → ℤ) (vals : List ℕ) : dotL g vals [] = 0 := by cases vals <;> rfl

/-- A node of the enumeration with its next degree `d`: every completion starts with a count `k` of `d`. -/
theorem enumA_child (vals pre : List ℕ) (d : ℕ) (ds : List ℕ) (hd : vals.drop pre.length = d :: ds)
    (v : List ℕ) (hv : v ∈ enumA (vals.drop pre.length) (Cell.N - pre.sum) (dotL fN vals pre) (dotL pN vals pre)
      (dotL iN vals pre)) :
    ∃ k w, v = k :: w ∧ k ≤ Cell.N - pre.sum ∧ prunedP vals (pre ++ [k]) = false ∧
      w ∈ enumA (vals.drop (pre ++ [k]).length) (Cell.N - (pre ++ [k]).sum) (dotL fN vals (pre ++ [k]))
        (dotL pN vals (pre ++ [k])) (dotL iN vals (pre ++ [k])) := by
  obtain ⟨hlen, hget⟩ := drop_get vals pre ds d hd
  rw [hd] at hv
  simp only [enumA, List.mem_flatMap, List.mem_range, forceInt_eq, forceNat_eq] at hv
  obtain ⟨k, hk, hv⟩ := hv
  split_ifs at hv with hp
  · simp at hv
  simp only [List.mem_map] at hv
  obtain ⟨w, hw, rfl⟩ := hv
  have e1 : ((pre ++ [k]).length) = pre.length + 1 := by simp
  have e2 : (pre ++ [k]).sum = pre.sum + k := by simp
  have hds : vals.drop (pre.length + 1) = ds := by
    rw [← List.drop_drop, hd]; rfl
  refine ⟨k, w, rfl, by omega, ?_, ?_⟩
  · simp only [prunedP, e1, e2, hds, dotL_snoc fN vals pre k hlen, hget, decide_eq_false_iff_not]
    rw [show Cell.N - (pre.sum + k) = Cell.N - pre.sum - k by omega]
    exact hp
  · simp only [e1, e2, hds, dotL_snoc fN vals pre k hlen, dotL_snoc pN vals pre k hlen,
      dotL_snoc iN vals pre k hlen, hget]
    rw [show Cell.N - (pre.sum + k) = Cell.N - pre.sum - k by omega]
    exact hw

theorem envGo_sound [QSet] (pars : List (ℤ × ℤ × ℤ)) (cov : List ℕ → List ℕ → Bool) (vals : List ℕ)
    (dlg : List (List ℕ × List Row))
    (hvn : vals.Nodup) (hcov : ∀ hv h, cov hv h = true → NoHist vals hv) (hdlg : ∀ e ∈ dlg, GoodN vals e.1 e.2) :
    ∀ (f : ℕ) (pre : List ℕ) (nd : List Row) (hs hs' : List (List ℕ)),
      envGo pars cov vals dlg f pre nd hs = some hs' → GoodN vals pre nd
  | 0, _, _, _, _, h => by simp [envGo] at h
  | f + 1, pre, nd, hs, hs', h => by
    simp only [envGo] at h
    by_cases hd : (dlg.any fun e => decide (e = (pre, nd))) = true
    · obtain ⟨e, he, ee⟩ := List.any_eq_true.mp hd
      simp only [decide_eq_true_eq] at ee
      subst ee
      exact hdlg _ he
    simp only [hd, Bool.false_eq_true, ↓reduceIte] at h
    -- the facts of a real graph
    have real : ∀ v, List.Forall₂ RowFit nd (clsZ vals (pre ++ v)) → ∀ (G : SimpleGraph (Fin Cell.N))
        [DecidableRel G.Adj], ¬ LeapsInBounds.BookRamsey.HasBook G Cell.m → ¬ LeapsInBounds.BookRamsey.HasBook Gᶜ Cell.n →
        (∀ u, G.degree u ∈ vals) →
        (∀ i < vals.length, #(univ.filter (fun u => G.degree u = vals.getD i 0)) = (pre ++ v).getD i 0) →
        (runSteps pars nd (hs.headD [])).1 = false ∧
          List.Forall₂ RowFit (runSteps pars nd (hs.headD [])).2 (clsZ vals (pre ++ v)) := by
      intro v hfit G _ red blue hdeg hcount
      obtain ⟨hnd, hmem, hcnt⟩ := clsZ_facts vals (pre ++ v) hvn G hdeg hcount
      exact runSteps_sound G _ hnd hmem hcnt red blue pars nd _ hfit
    rcases e : runSteps pars nd (hs.headD []) with ⟨b, nd'⟩
    rw [e] at h
    cases b
    swap
    · intro v _ hfit G _ red blue hdeg hcount
      have := (real v hfit G red blue hdeg hcount).1
      rw [e] at this
      simp at this
    dsimp only at h
    by_cases h0 : Cell.N - pre.sum = 0
    · simp only [h0, ↓reduceIte] at h
      by_cases hc : covA (fun hv => cov hv (hs.headD [])) (vals.drop pre.length) 0 (dotL fN vals pre)
          (dotL pN vals pre) (dotL iN vals pre) pre.reverse = true
      · intro v hv _
        rw [h0] at hv
        have := covA_enumA _ _ _ _ _ _ _ hc v hv
        rw [List.reverse_reverse] at this
        exact hcov _ _ this
      · exfalso
        revert h
        split
        · rename_i hc'; exact absurd hc' hc
        · simp
    simp only [h0, ↓reduceIte] at h
    rcases hd0 : vals.drop pre.length with _ | ⟨d, ds⟩
    · intro v hv
      rw [hd0] at hv
      simp [enumA, h0] at hv
    rw [hd0] at h
    dsimp only at h
    have hk := kidsGo_sound vals pre nd' d (envGo pars cov vals dlg f)
      (fun pre' nd'' hs1 hs2 h' => envGo_sound pars cov vals dlg hvn hcov hdlg f pre' nd'' hs1 hs2 h') _ _ _ h
    obtain ⟨hlen, hget0⟩ := drop_get vals pre ds d hd0
    have hget : vals.getD pre.length 0 = d := by rw [getD_lt _ hlen, hget0]
    intro v hv hfit G _ red blue hdeg hcount
    obtain ⟨k, w, rfl, hkl, hnp, hw⟩ := enumA_child vals pre d ds hd0 v hv
    have hfit' := (real (k :: w) hfit G red blue hdeg hcount).2
    rw [e] at hfit'
    have hat : (pre ++ k :: w).getD pre.length 0 = k := by simp
    -- the class of `d`
    have pk : ∀ p ∈ clsZ vals (pre ++ k :: w), p.1 = (d : ℤ) → p.2 = (k : ℤ) := by
      intro p hp ep
      rw [clsZ_at vals _ hvn pre.length hlen p hp (by rw [hget]; exact ep), hat]
    rcases hk k (List.mem_range.mpr (by omega)) with hp | hm | hg
    · rw [hp] at hnp; simp at hnp
    · exfalso
      obtain ⟨r, hr, hrr⟩ := List.any_eq_true.mp hm
      simp only [Bool.and_eq_true, decide_eq_true_eq, Bool.not_eq_true'] at hrr
      obtain ⟨⟨e1, e2⟩, e3⟩ := hrr
      obtain ⟨p, hp, hrp⟩ := exists_fit hfit' r hr
      have := pk p hp (by rw [← hrp.1, e1])
      rw [hrp.2.2.2 e2] at this
      exact e3 this
    · have hfc : List.Forall₂ RowFit (setD nd' d k) (clsZ vals ((pre ++ [k]) ++ w)) := by
        rw [List.append_assoc, List.singleton_append]
        apply fit_map _ nd' _ hfit'
        intro r _ p hp hrp
        by_cases er : r.1 = (d : ℤ)
        · simp only [er, ↓reduceIte]
          have := pk p hp (by rw [← hrp.1, er])
          exact ⟨by rw [← hrp.1, er], by positivity, by rw [this], fun _ => this⟩
        · simp only [er, ↓reduceIte]; exact hrp
      have := hg w hw hfc G red blue hdeg
      rw [List.append_assoc, List.singleton_append] at this
      exact this hcount

/-- A subtree accepted by the check. -/
theorem goodN_of_check [QSet] (pars : List (ℤ × ℤ × ℤ)) (cov : List ℕ → List ℕ → Bool) (vals : List ℕ)
    (dlg : List (List ℕ × List Row)) (hvn : vals.Nodup) (hcov : ∀ hv h, cov hv h = true → NoHist vals hv)
    (hdlg : ∀ e ∈ dlg, GoodN vals e.1 e.2) (f : ℕ) (pre : List ℕ) (nd : List Row) (hs : List (List ℕ))
    (h : (envGo pars cov vals dlg f pre nd hs).isSome = true) : GoodN vals pre nd := by
  obtain ⟨hs', e⟩ := Option.isSome_iff_exists.mp h
  exact envGo_sound pars cov vals dlg hvn hcov hdlg f pre nd hs hs' e

/-- The starting rows: every degree open. -/
def nd0 (vals : List ℕ) : List Row := vals.map (fun (d : ℕ) => ((d : ℤ), (0 : ℤ), true))

/-- `R(B_m, B_n) ≤ N` from the window and an accepted check of the whole tree. -/
theorem upper_of_env [QSet] (vals : List ℕ) (fs ps : List ℤ) (M : ℤ) (pars : List (ℤ × ℤ × ℤ))
    (cov : List ℕ → List ℕ → Bool)
    (dlg : List (List ℕ × List Row)) (f : ℕ) (hs : List (List ℕ)) (hw : histWin vals fs ps M = true)
    (hcov : ∀ hv h, cov hv h = true → NoHist vals hv) (hdlg : ∀ e ∈ dlg, GoodN vals e.1 e.2)
    (h : (envGo pars cov vals dlg f [] (nd0 vals) hs).isSome = true) :
    LeapsInBounds.BookRamsey.UpperBound Cell.m Cell.n Cell.N := by
  have hvn : vals.Nodup := by
    simp only [histWin, Bool.and_eq_true, decide_eq_true_eq] at hw; exact hw.1.1.1.1
  obtain ⟨hs', e⟩ := Option.isSome_iff_exists.mp h
  have g := envGo_sound pars cov vals dlg hvn hcov hdlg f [] (nd0 vals) hs hs' e
  apply upper_of_acc vals fs ps M (enumA vals Cell.N 0 0 0)
  · simp only [histAcc, decide_true, Bool.and_true]
    exact hw
  · intro hv hmem
    have := g hv (by simpa [dotL_nil] using hmem)
    simp only [List.nil_append] at this
    apply this
    rw [nd0, map_range_getD _ vals, clsZ, List.forall₂_map_left_iff, List.forall₂_map_right_iff, List.forall₂_same]
    intro i _
    exact ⟨rfl, le_rfl, by positivity, fun h => by simp at h⟩

/-- The rows of a node: the prefix counts fixed, the other degrees open unless eliminated (`el`). -/
def mkNd : List ℕ → List ℕ → List ℕ → List Row
  | [], _, _ => []
  | d :: ds, k :: pre, el => ((d : ℤ), (k : ℤ), false) :: mkNd ds pre el
  | d :: ds, [], el => ((d : ℤ), (0 : ℤ), !el.contains d) :: mkNd ds [] el

theorem good_nil (vals : List ℕ) : ∀ e ∈ ([] : List (List ℕ × List Row)), GoodN vals e.1 e.2 := by simp

theorem good_cons (vals : List ℕ) {p : List ℕ} {n : List Row} {l : List (List ℕ × List Row)} (h : GoodN vals p n)
    (t : ∀ e ∈ l, GoodN vals e.1 e.2) : ∀ e ∈ (p, n) :: l, GoodN vals e.1 e.2 := by
  intro e he
  rcases List.mem_cons.mp he with rfl | he
  · exact h
  · exact t e he

omit [Cell] in
theorem mkNd_nil : ∀ vals : List ℕ, mkNd vals [] [] = nd0 vals
  | [] => rfl
  | d :: ds => by simp [mkNd, nd0, mkNd_nil ds]

/-- `R(B_m, B_n) ≤ N` from the window and the root of the tree. -/
theorem upper_of_good (vals : List ℕ) (fs ps : List ℤ) (M : ℤ) (hw : histWin vals fs ps M = true)
    (g : GoodN vals [] (mkNd vals [] [])) : LeapsInBounds.BookRamsey.UpperBound Cell.m Cell.n Cell.N := by
  have e0 : mkNd vals [] [] = nd0 vals := mkNd_nil vals
  rw [e0] at g
  apply upper_of_acc vals fs ps M (enumA vals Cell.N 0 0 0)
  · simp only [histAcc, decide_true, Bool.and_true]
    exact hw
  · intro hv hmem
    have := g hv (by simpa [dotL_nil] using hmem)
    simp only [List.nil_append] at this
    apply this
    rw [nd0, map_range_getD _ vals, clsZ, List.forall₂_map_left_iff, List.forall₂_map_right_iff, List.forall₂_same]
    intro i _
    exact ⟨rfl, le_rfl, by positivity, fun h => by simp at h⟩

/-! ## Compact node names -/

/-- A prefix from its base-32 digits below a leading `1`. -/
def decPreF : ℕ → ℕ → List ℕ
  | 0, _ => []
  | f + 1, P => if P ≤ 1 then [] else (P % 32) :: decPreF f (P / 32)

def decPre (P : ℕ) : List ℕ := decPreF 40 P

/-- The steps of a node from their base-256 digits. -/
def decCodesF : ℕ → ℕ → List ℕ
  | 0, _ => []
  | f + 1, h => if h = 0 then [] else (h % 256) :: decCodesF f (h / 256)

def decCodes (h : ℕ) : List ℕ := decCodesF 8 h

/-- The rows of a node: the prefix counts fixed, the other degrees open unless their bit in `E` is set. -/
def mkNdM : List ℕ → List ℕ → ℕ → List Row
  | [], _, _ => []
  | d :: ds, k :: pre, E => ((d : ℤ), (k : ℤ), false) :: mkNdM ds pre (E / 2)
  | d :: ds, [], E => ((d : ℤ), (0 : ℤ), E % 2 == 0) :: mkNdM ds [] (E / 2)

/-- The node named `(P, E)` is good. -/
def GoodE (vals : List ℕ) (P E : ℕ) : Prop := GoodN vals (decPre P) (mkNdM vals (decPre P) E)

theorem goodE_nil (vals : List ℕ) : ∀ e ∈ ([] : List (ℕ × ℕ)), GoodE vals e.1 e.2 := by simp

theorem goodE_cons (vals : List ℕ) {P E : ℕ} {l : List (ℕ × ℕ)} (h : GoodE vals P E)
    (t : ∀ e ∈ l, GoodE vals e.1 e.2) : ∀ e ∈ (P, E) :: l, GoodE vals e.1 e.2 := by
  intro e he
  rcases List.mem_cons.mp he with rfl | he
  · exact h
  · exact t e he

/-- A subtree accepted by the check, with compact names and hints. -/
theorem goodE_of_check [QSet] (pars : List (ℤ × ℤ × ℤ)) (cov : List ℕ → List ℕ → Bool) (vals : List ℕ)
    (hvn : vals.Nodup)
    (hcov : ∀ hv h, cov hv h = true → NoHist vals hv) (dlg : List (ℕ × ℕ)) (hdlg : ∀ e ∈ dlg, GoodE vals e.1 e.2)
    (f P E : ℕ) (hs : List ℕ)
    (h : (envGo pars cov vals (dlg.map (fun e => (decPre e.1, mkNdM vals (decPre e.1) e.2))) f (decPre P)
      (mkNdM vals (decPre P) E) (hs.map decCodes)).isSome = true) : GoodE vals P E := by
  apply goodN_of_check pars cov vals _ hvn hcov _ f _ _ _ h
  intro e he
  obtain ⟨e', he', rfl⟩ := List.mem_map.mp he
  exact hdlg e' he'

/-- Evaluates a list of numbers once. -/
def forceLN {α : Type} : List ℕ → (List ℕ → α) → α
  | [], k => k []
  | x :: l, k => forceNat x (fun x' => forceLN l (fun l' => k (x' :: l')))

omit [Cell] in
theorem forceLN_eq {α : Type} : ∀ (l : List ℕ) (k : List ℕ → α), forceLN l k = k l
  | [], _ => rfl
  | x :: l, k => by simp only [forceLN, forceNat_eq, forceLN_eq l]

/-- Evaluates a list of nodes once. -/
def forceDl {α : Type} : List (List ℕ × List Row) → (List (List ℕ × List Row) → α) → α
  | [], k => k []
  | (p, r) :: l, k => forceLN p (fun p' => forceRw r (fun r' => forceDl l (fun l' => k ((p', r') :: l'))))

omit [Cell] in
theorem forceDl_eq {α : Type} : ∀ (l : List (List ℕ × List Row)) (k : List (List ℕ × List Row) → α), forceDl l k = k l
  | [], _ => rfl
  | (p, r) :: l, k => by simp only [forceDl, forceLN_eq, forceRw_eq, forceDl_eq l]

/-- `goodE_of_check` with the names decoded once and the hints as nested lists. -/
theorem goodE_of_force [QSet] (pars : List (ℤ × ℤ × ℤ)) (cov : List ℕ → List ℕ → Bool) (vals : List ℕ)
    (hvn : vals.Nodup)
    (hcov : ∀ hv h, cov hv h = true → NoHist vals hv) (dlg : List (ℕ × ℕ)) (hdlg : ∀ e ∈ dlg, GoodE vals e.1 e.2)
    (f P E : ℕ) (hs : List (List ℕ))
    (h : forceDl (dlg.map (fun e => (decPre e.1, mkNdM vals (decPre e.1) e.2))) (fun dl =>
      forceLN (decPre P) (fun pre => forceRw (mkNdM vals pre E) (fun nd =>
        (envGo pars cov vals dl f pre nd hs).isSome))) = true) : GoodE vals P E := by
  rw [forceDl_eq, forceLN_eq, forceRw_eq] at h
  apply goodN_of_check pars cov vals _ hvn hcov _ f _ _ _ h
  intro e he
  obtain ⟨e', he', rfl⟩ := List.mem_map.mp he
  exact hdlg e' he'

/-- Evaluates a list of hint lists once (a decoded hint string is otherwise decoded again at every use). -/
def forceLLN {α : Type} : List (List ℕ) → (List (List ℕ) → α) → α
  | [], k => k []
  | x :: l, k => forceLN x (fun x' => forceLLN l (fun l' => k (x' :: l')))

omit [Cell] in
theorem forceLLN_eq {α : Type} : ∀ (l : List (List ℕ)) (k : List (List ℕ) → α), forceLLN l k = k l
  | [], _ => rfl
  | x :: l, k => by simp only [forceLLN, forceLN_eq, forceLLN_eq l]

/-- `goodE_of_force` with the hint lists evaluated once. -/
theorem goodE_of_forceH [QSet] (pars : List (ℤ × ℤ × ℤ)) (cov : List ℕ → List ℕ → Bool) (vals : List ℕ)
    (hvn : vals.Nodup)
    (hcov : ∀ hv h, cov hv h = true → NoHist vals hv) (dlg : List (ℕ × ℕ)) (hdlg : ∀ e ∈ dlg, GoodE vals e.1 e.2)
    (f P E : ℕ) (hs : List (List ℕ))
    (h : forceLLN hs (fun hs => forceDl (dlg.map (fun e => (decPre e.1, mkNdM vals (decPre e.1) e.2))) (fun dl =>
      forceLN (decPre P) (fun pre => forceRw (mkNdM vals pre E) (fun nd =>
        (envGo pars cov vals dl f pre nd hs).isSome)))) = true) : GoodE vals P E := by
  rw [forceLLN_eq] at h
  exact goodE_of_force pars cov vals hvn hcov dlg hdlg f P E hs h

omit [Cell] in
theorem mkNdM_nil : ∀ vals : List ℕ, mkNdM vals [] 0 = nd0 vals
  | [] => rfl
  | d :: ds => by simp [mkNdM, nd0, mkNdM_nil ds]

/-- `R(B_m, B_n) ≤ N` from the window and the root `(1, 0)` of the tree. -/
theorem upper_of_goodE (vals : List ℕ) (fs ps : List ℤ) (M : ℤ) (hw : histWin vals fs ps M = true)
    (g : GoodE vals 1 0) : LeapsInBounds.BookRamsey.UpperBound Cell.m Cell.n Cell.N := by
  have e1 : decPre 1 = [] := rfl
  unfold GoodE at g
  rw [e1, mkNdM_nil, ← mkNd_nil] at g
  exact upper_of_good vals fs ps M hw g

end LeapsInBounds.Proofs.BookRamseyGen
