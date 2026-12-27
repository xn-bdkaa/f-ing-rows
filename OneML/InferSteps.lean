import OneML.Infer

/-!
# The basic steps of inference never give up (for `OneML/InferStops.lean`)
-/

namespace OneML.Principal

open Ty

section
variable {n : Nat} {U : Unks} {O : Shape} {K : List Kind}

theorem Ask.congr_some {P Q : (Nat → Ty) → Den → Prop} {h : ∀ θ d, Sol U θ → (P θ d ↔ Q θ d)} {a : Ask n U O P} (ha : a.isSome) : (Ask.congr h a).isSome := by
  simpa [Ask.congr] using ha

theorem Ask.after_some {O₀ : Shape} {P : (Nat → Ty) → Den → Prop} {P₂ : (Nat → Ty) → Den → Den → Prop} {hl : ∀ g, Local n fun θ => P₂ θ g} {a : Ans n U O₀ P}
    {k : ∀ n' U' S d, n ≤ n' → IsSub n U n' U' S → O₀ U' n' d → d.Low n' → Ask n' U' O fun θ' => P₂ (Principal.after n U S θ') (d.fillIn θ')}
    (hk : ∀ n' U' S d (h : IsAns n U O₀ P n' U' S d), (k n' U' S d h.le h.sub h.out h.low).isSome) : (Ask.after hl a k).isSome := by
  cases a with
  | no a => rfl
  | ok n' U' S d h => simpa [Ask.after, Ans.bindO] using hk n' U' S d h

theorem Ask.expect_some {P₂ : (Nat → Ty) → Ty → Ty → Den → Prop} {K' : List Kind} {κ κ₁ κ₂ : Kind} [κ.NotCon] {t : Ty} {f g : Ty → Ty → Ty} {ht : PWF U K' t κ} {hlt : ∀ i ∈ t.unks, i < n}
    {hf : ∀ U a b, PWF U K a κ₁ → PWF U K b κ₂ → PWF U K' (f a b) κ} {hu : ∀ a b i, i ∈ (f a b).unks → i ∈ a.unks ∨ i ∈ b.unks}
    {hg : ∀ a b θ, (f a b).fillIn θ = g (a.fillIn θ) (b.fillIn θ)} {hl : ∀ a b, Local n fun θ => P₂ θ a b}
    {k : ∀ n' U' S a b, n ≤ n' → IsSub n U n' U' S → PWF U' K a κ₁ → PWF U' K b κ₂ → (∀ i ∈ a.unks, i < n') → (∀ i ∈ b.unks, i < n') →
      Ask n' U' O fun θ' => P₂ (Principal.after n U S θ') (a.fillIn θ') (b.fillIn θ')}
    (hk : ∀ n' U' S a b h₁ h₂ h₃ h₄ h₅ h₆, (k n' U' S a b h₁ h₂ h₃ h₄ h₅ h₆).isSome) : (Ask.expect K K' κ κ₁ κ₂ t f g ht hlt hf hu hg hl k).isSome := by
  unfold Ask.expect
  exact Ask.congr_some (Ask.after_some fun _ _ _ _ _ => Ask.congr_some (hk ..))

theorem Ask.fresh_some {P₂ : (Nat → Ty) → Ty → Den → Prop} {κ : Kind} {hl : ∀ t, Local n fun θ => P₂ θ t}
    {k : ∀ n' U' S t, n ≤ n' → IsSub n U n' U' S → PWF U' K t κ → (∀ i ∈ t.unks, i < n') → Ask n' U' O fun θ' => P₂ (Principal.after n U S θ') (t.fillIn θ')}
    (hk : ∀ n' U' S t h₁ h₂ h₃ h₄, (k n' U' S t h₁ h₂ h₃ h₄).isSome) : (Ask.fresh K κ hl k).isSome := by
  unfold Ask.fresh
  exact Ask.congr_some (Ask.after_some fun _ _ _ _ _ => Ask.congr_some (hk ..))

theorem Ask.down_some {P₂ : (Nat → Ty) → Den → Den → Prop} {K' : List Kind} {d : Den} {hK : K <+: K'} {hd : d.PW U K'} {hld : d.Low n} {hl : ∀ d, Local n fun θ => P₂ θ d}
    {k : ∀ n' U' S d', n ≤ n' → IsSub n U n' U' S → Den.PW U' K d' → d'.Low n' → Ask n' U' O fun θ' => P₂ (Principal.after n U S θ') (d'.fillIn θ')}
    (hk : ∀ n' U' S d' (h : IsAns n U (fun U _ g => g.PW U K) (fun θ g => g = d.fillIn θ ∧ g.WF K) n' U' S d'), (k n' U' S d' h.le h.sub h.out h.low).isSome) : (Ask.down d hK hd hld hl k).isSome := by
  unfold Ask.down
  exact Ask.congr_some (Ask.after_some fun _ _ _ _ h => hk _ _ _ _ h)

theorem AskT.next_some {κ : Kind} {Q : (Nat → Ty) → Ty → Prop} {P₂ : (Nat → Ty) → Ty → Den → Prop} {o : Option Nat} {a : AskT n U K κ Q o} {hl : ∀ t, Local n fun θ => P₂ θ t}
    {k : ∀ n' U' S t, n ≤ n' → IsSub n U n' U' S → PWF U' K t κ o → (∀ i ∈ t.unks, i < n') → Ask n' U' O fun θ' => P₂ (Principal.after n U S θ') (t.fillIn θ')}
    (ha : a.isSome) (hk : ∀ n' U' S t h₁ h₂ h₃ h₄, (k n' U' S t h₁ h₂ h₃ h₄).isSome) : (AskT.next a hl k).isSome := by
  obtain ⟨a, rfl⟩ := Option.isSome_iff_exists.mp ha
  unfold AskT.next
  exact Ask.congr_some (Ask.after_some fun _ _ _ _ _ => Ask.congr_some (hk ..))

theorem Ask.check_some {A : (Nat → Ty) → Prop} {P₂ : (Nat → Ty) → Den → Prop} {a : AskC n U A} {hl : Local n P₂}
    {k : ∀ n' U' S, n ≤ n' → IsSub n U n' U' S → Ask n' U' O fun θ' => P₂ (Principal.after n U S θ')}
    (ha : a.isSome) (hk : ∀ n' U' S h₁ h₂, (k n' U' S h₁ h₂).isSome) : (Ask.check a hl k).isSome := by
  obtain ⟨a, rfl⟩ := Option.isSome_iff_exists.mp ha
  unfold Ask.check
  exact Ask.congr_some (Ask.after_some fun _ _ _ _ _ => hk ..)

theorem Ask.look_some {P₂ : (Nat → Ty) → Ty → Den → Prop} {κ : Kind} {w : Bool} {l : String} {r : Ty} {hr : PWF U K r κ} {hlr : ∀ i ∈ r.unks, i < n} {hl : ∀ a, Local n fun θ => P₂ θ a}
    {k : ∀ n' U' S a, n ≤ n' → IsSub n U n' U' S → PWF U' K a .ty → (∀ i ∈ a.unks, i < n') → Ask n' U' O fun θ' => P₂ (Principal.after n U S θ') (a.fillIn θ')}
    (hk : ∀ n' U' S a h₁ h₂ h₃ h₄, (k n' U' S a h₁ h₂ h₃ h₄).isSome) : (Ask.look w l r hr hlr hl k).isSome := by
  cases κ with
  | ty | con _ => rfl
  | row ls =>
    unfold Ask.look; dsimp only
    split
    · rfl
    · exact Ask.congr_some (Ask.expect_some fun _ _ _ _ _ _ _ _ _ _ _ => hk ..)

theorem Ask.list_some {ks : List Kind} {Q : (Nat → Ty) → List Ty → Prop} {P₂ : (Nat → Ty) → List Ty → Den → Prop}
    {a : Ask n U (ListShape K ks) fun θ g => ∃ L, WFs K L ks ∧ Q θ L ∧ g = encL L} {hl : ∀ L, Local n fun θ => P₂ θ L}
    {k : ∀ n' U' S L, n ≤ n' → IsSub n U n' U' S → Pats n' U' K L ks → Ask n' U' O fun θ' => P₂ (Principal.after n U S θ') (L.map (fillIn θ'))}
    (ha : a.isSome) (hk : ∀ n' U' S L h₁ h₂ h₃, (k n' U' S L h₁ h₂ h₃).isSome) : (Ask.list a hl k).isSome := by
  obtain ⟨a, rfl⟩ := Option.isSome_iff_exists.mp ha
  unfold Ask.list
  exact Ask.congr_some (Ask.after_some fun _ _ _ _ _ => Ask.congr_some (hk ..))

theorem follow_some : ∀ (ls : List String) {n : Nat} {U : Unks} {u : Ty} (hu : PWF U K u .ty) (hl : ∀ i ∈ u.unks, i < n), (follow_ask ls u hu hl).isSome
  | [], _, _, _, _, _ => by unfold follow_ask; exact Ask.congr_some (Ask.expect_some fun _ _ _ _ _ _ _ _ _ _ _ => rfl)
  | _ :: ls, _, _, _, _, _ => by unfold follow_ask; exact Ask.congr_some (Ask.expect_some fun _ _ _ _ _ _ _ _ _ _ _ => follow_some ls _ _)

theorem AskT.nextS_some {κ : Kind} {Q : (Nat → Ty) → Ty → Prop} {P₂ : (Nat → Ty) → Ty → Den → Prop} {o : Option Nat} {a : AskT n U K κ Q o} {m : Nat} {hs : ∀ θ t, Q θ t → t.Shape m} {hl : ∀ t, Local n fun θ => P₂ θ t}
    {k : ∀ n' U' S t, n ≤ n' → IsSub n U n' U' S → PWF U' K t κ o → (∀ i ∈ t.unks, i < n') → t.Shape m → Ask n' U' O fun θ' => P₂ (Principal.after n U S θ') (t.fillIn θ')}
    (ha : a.isSome) (hk : ∀ n' U' S t h₁ h₂ h₃ h₄ h₅, (k n' U' S t h₁ h₂ h₃ h₄ h₅).isSome) : (AskT.nextS a hs hl k).isSome := by
  obtain ⟨a, rfl⟩ := Option.isSome_iff_exists.mp ha
  unfold AskT.nextS
  exact Ask.congr_some (Ask.after_some fun _ _ _ _ _ => Ask.congr_some (hk ..))

theorem AskT.open_some {κ : Kind} {o : Option Nat} {Q : (Nat → Ty) → Ty → Prop} {hq : ∀ θ, Sol U θ → ∀ t, t.WF K κ o → Q θ t → t.WF K κ} {a : AskT n U K κ Q} (h : a.isSome) : (AskT.open hq a).isSome := by
  unfold AskT.open; rw [Option.isSome_map]; exact h

theorem strip_some {κs : List String} : ∀ (ls : List String) {n : Nat} {U : Unks} {prev : List String} {r : Ty} {hn : ls.Nodup} {hr : PWF U K r (.row prev)} {hl : ∀ i ∈ r.unks, i < n},
    (stripA κs ls prev r hn hr hl).isSome
  | [], _, _, _, _, _, _, _ => by unfold stripA; exact Ask.congr_some (Ask.expect_some fun _ _ _ _ _ _ _ _ _ _ _ => rfl)
  | l :: ls, _, _, _, _, _, _, _ => by
    unfold stripA; split
    · rfl
    · exact Ask.congr_some (Ask.expect_some fun _ _ _ _ _ _ _ _ _ _ _ => strip_some ls)

theorem rest_some {K₀ : List Kind} {hK : K₀ <+: K} {x : Nat} {ls κs : List String} {Γ : Den} {hΓ : Γ.PW U K₀} {hl : Γ.Low n} : (restA hK x ls κs Γ hΓ hl).isSome := by
  unfold restA; split
  · split
    · rfl
    · exact Ask.congr_some (Ask.expect_some fun _ _ _ _ _ _ _ _ _ _ _ => strip_some ls)
  · rfl

theorem resolveO_some {K₀ ks : List Kind} {hK : K₀ <+: K} {o : Option Nat} : ∀ (w : WTy) {κ : Kind} {n : Nat} {U : Unks} {Γ : Den} {own : Nat → Ty} {hΓ : Γ.PW U K₀} {hl : Γ.Low n} {ho : OwnOK n U K ks own},
    (resolveO hK (o := o) w κ Γ own hΓ hl ho).isSome
  | .int, κ, _, _, _, _, _, _, _ | .bool, κ, _, _, _, _, _, _, _ | .nil, κ, _, _, _, _, _, _, _ => by cases κ <;> rfl
  | .bv _ _, κ, _, _, _, _, _, _, _ => by cases κ <;> first | rfl | (unfold resolveO; split <;> rfl)
  | .own i, κ, _, _, _, _, _, _, _ => by
    unfold resolveO; split
    · split <;> rfl
    · dsimp only; split
      all_goals first | rfl | (split <;> rfl) | exact AskT.open_some (Ask.congr_some (Ask.expect_some fun _ _ _ _ _ _ _ _ _ _ _ => rfl))
  | .path x ls, κ, _, _, _, _, _, _, _ => by
    unfold resolveO; split
    · rfl
    · dsimp only; split
      all_goals first | rfl | exact AskT.open_some (Ask.congr_some (follow_some _ _ _))
  | .same x ls, κ, _, _, _, _, _, _, _ => by
    cases κ with
    | row κs => unfold resolveO; exact AskT.open_some rest_some
    | _ => rfl
  | .ownA i a, κ, _, _, _, _, _, _, _ => by
    unfold resolveO; split
    · rfl
    · dsimp only; split
      all_goals first | rfl | (split <;> first | rfl | exact Ask.congr_some (AskT.nextS_some (resolveO_some a) fun _ _ _ _ _ _ _ _ _ => rfl))
  | .pathA x ls a, κ, _, _, _, _, _, _, _ => by
    unfold resolveO; split
    · rfl
    · dsimp only; split
      all_goals first | rfl | exact Ask.congr_some (AskT.nextS_some (resolveO_some a) fun _ _ _ _ _ _ _ _ _ => rfl)
  | .arr a b, κ, _, _, _, _, _, _, _ => by
    cases κ with
    | row _ | con _ => rfl
    | ty => unfold resolveO; exact Ask.congr_some (AskT.next_some (resolveO_some a) fun _ _ _ _ _ _ _ _ => Ask.congr_some (AskT.next_some (resolveO_some b) fun _ _ _ _ _ _ _ _ => rfl))
  | .typ a, κ, _, _, _, _, _, _, _ => by
    cases κ with
    | row _ | con _ => rfl
    | ty => unfold resolveO; exact Ask.congr_some (AskT.next_some (resolveO_some a) fun _ _ _ _ _ _ _ _ => rfl)
  | .rcd a, κ, _, _, _, _, _, _, _ => by
    cases κ with
    | row _ | con _ => rfl
    | ty => unfold resolveO; exact Ask.congr_some (AskT.next_some (resolveO_some a) fun _ _ _ _ _ _ _ _ => rfl)
  | .cons l a r, κ, _, _, _, _, _, _, _ => by
    cases κ with
    | ty | con _ => rfl
    | row ls =>
      unfold resolveO; split
      · rfl
      · exact Ask.congr_some (AskT.next_some (resolveO_some a) fun _ _ _ _ _ _ _ _ => Ask.congr_some (AskT.next_some (resolveO_some r) fun _ _ _ _ _ _ _ _ => rfl))

theorem resolve_some {K₀ ks : List Kind} {hK : K₀ <+: K} (w : WTy) {κ : Kind} {n : Nat} {U : Unks} {Γ : Den} {own : Nat → Ty} {hΓ : Γ.PW U K₀} {hl : Γ.Low n} {ho : OwnOK n U K ks own} :
    (resolve hK w κ Γ own hΓ hl ho).isSome := resolveO_some w

theorem types_some {ks k₁ k₂ : List Kind} {κ : Kind} : ∀ (ts : List String) {n : Nat} {U : Unks} {k₀ : List Kind} {r : Ty} {pre post : List Ty} {e : ks = k₁ ++ k₀ ++ ts.map (fun _ => .ty) ++ k₂}
    {hr : PWF U K r κ} {hl : ∀ i ∈ r.unks, i < n} {h₁ : Pats n U K pre (k₁ ++ k₀)} {h₂ : Pats n U K post k₂}, (typesA (k₁ := k₁) (k₂ := k₂) ts k₀ r pre post e hr hl h₁ h₂).isSome
  | [], _, _, _, _, _, _, _, _, _, _, _ => rfl
  | l :: ts, _, _, _, _, _, _, _, _, _, _, _ => by
    unfold typesA; exact Ask.congr_some (Ask.look_some fun _ _ _ _ _ _ _ _ => Ask.congr_some (types_some ts))

theorem heads_some {s : Sig} {hs : s.WF} {r : Ty} {hr : PWF U K r (.row [])} {hl : ∀ i ∈ r.unks, i < n} : (headsA s hs r hr hl).isSome := by
  unfold headsA; split
  · exact Ask.congr_some (types_some _)
  · exact Ask.congr_some (AskT.next_some (strip_some _) fun _ _ _ _ _ _ _ _ => Ask.congr_some (types_some _))

theorem is_some {ks : List Kind} {w : WTy} {κ : Kind} [κ.NotCon] {Γ : Den} {own : Nat → Ty} {t : Ty} {hΓ : Γ.PW U K} {hΓl : Γ.Low n} {ho : OwnOK n U K ks own} {ht : PWF U K t κ} {hl : ∀ i ∈ t.unks, i < n} :
    (isA w Γ own t hΓ hΓl ho ht hl).isSome := by
  unfold isA; exact Ask.congr_some (AskT.next_some (resolve_some w) fun _ _ _ _ _ _ _ _ => Ask.congr_some rfl)

theorem ends_some {w : WTy} {ls₀ : List String} {Γ : Den} {t : Ty} {hΓ : Γ.PW U K} {hΓl : Γ.Low n} {ht : PWF U K t (.row [])} {hl : ∀ i ∈ t.unks, i < n} : (endsA w ls₀ Γ t hΓ hΓl ht hl).isSome := by
  unfold endsA; split
  · rfl
  · split
    · exact Ask.congr_some (AskT.next_some (strip_some _) fun _ _ _ _ _ _ _ _ => Ask.congr_some is_some)
    · rfl

theorem fits_some {ks : List Kind} : ∀ (w : WTy) {κ : Kind} [κ.NotCon] {n : Nat} {U : Unks} {Γ : Den} {own : Nat → Ty} {t : Ty} {hΓ : Γ.PW U K} {hΓl : Γ.Low n} {ho : OwnOK n U K ks own} {ht : PWF U K t κ}
    {hl : ∀ i ∈ t.unks, i < n}, (fitsA w Γ own t hΓ hΓl ho ht hl).isSome
  | .int, _, _, _, _, _, _, _, _, _, _, _, _ | .bool, _, _, _, _, _, _, _, _, _, _, _, _ | .own _, _, _, _, _, _, _, _, _, _, _, _, _ | .path _ _, _, _, _, _, _, _, _, _, _, _, _, _
  | .typ _, _, _, _, _, _, _, _, _, _, _, _, _ | .ownA _ _, _, _, _, _, _, _, _, _, _, _, _, _ | .pathA _ _ _, _, _, _, _, _, _, _, _, _, _, _, _
  | .bv _ _, _, _, _, _, _, _, _, _, _, _, _, _ => by unfold fitsA; exact is_some
  | .nil, _, _, _, _, _, _, _, _, _, _, _, _ | .same _ _, _, _, _, _, _, _, _, _, _, _, _, _ => by unfold fitsA; rfl
  | .rcd r, κ, _, _, _, _, _, _, _, _, _, _, _ => by
    cases κ with
    | con _ => exact absurd (‹Kind.NotCon _›.ne) id
    | row _ => unfold fitsA; rfl
    | ty => unfold fitsA; exact Ask.congr_some (Ask.expect_some fun _ _ _ _ _ _ _ _ _ _ _ => Ask.congr_some (Ask.check_some (fits_some r) fun _ _ _ _ _ => Ask.congr_some ends_some))
  | .arr a b, κ, _, _, _, _, _, _, _, _, _, _, _ => by
    cases κ with
    | con _ => exact absurd (‹Kind.NotCon _›.ne) id
    | row _ => unfold fitsA; rfl
    | ty => unfold fitsA; exact Ask.congr_some (Ask.expect_some fun _ _ _ _ _ _ _ _ _ _ _ => Ask.congr_some (Ask.check_some is_some fun _ _ _ _ _ => Ask.congr_some (fits_some b)))
  | .cons l a r, κ, _, _, _, _, _, _, _, _, _, _, _ => by
    unfold fitsA; exact Ask.congr_some (Ask.look_some fun _ _ _ _ _ _ _ _ => Ask.congr_some (Ask.check_some (fits_some a) fun _ _ _ _ _ => Ask.congr_some (fits_some r)))

theorem match_some {s : Sig} {hs : s.WF} {Γ : Den} {hΓ : Γ.PW U K} {hΓl : Γ.Low n} {r : Ty} {hr : PWF U K r (.row [])} {hl : ∀ i ∈ r.unks, i < n} {ck : List Kind} {C : List Ty} {hC : Pats n U K C ck} :
    (matchSig s hs Γ hΓ hΓl r hr hl C hC).isSome := by
  unfold matchSig
  exact Ask.congr_some (Ask.list_some heads_some fun _ _ _ _ _ _ _ => Ask.congr_some (Ask.check_some (fits_some _) fun _ _ _ _ _ => Ask.congr_some (Ask.check_some ends_some fun _ _ _ _ _ => rfl)))

theorem mod_some {ls : List String} {d : Den} {hd : d.PW U K} {hl : d.Low n} : (modA ls d hd hl).isSome := by
  cases d with
  | sm t => unfold modA; exact Ask.congr_some (Ask.expect_some fun _ _ _ _ _ _ _ _ _ _ _ => rfl)
  | mod r b =>
    unfold modA; dsimp only; split
    · rfl
    · exact Ask.congr_some (Ask.expect_some fun _ _ _ _ _ _ _ _ _ _ _ => rfl)
  | _ => rfl

theorem self_some {s : SigF} {hs : s.WF} {hsc : s.Scoped} {Γ : Den} {hΓ : Γ.PW U K} {hΓl : Γ.Low n} {β : Den} {hβ : β.PW U K} {hβl : β.Low n} : (selfA s hs hsc Γ hΓ hΓl β hβ hβl).isSome := by
  unfold selfA; split
  · exact Ask.congr_some (AskT.next_some (resolve_some _) fun _ _ _ _ _ _ _ _ => rfl)
  · rfl

end

end OneML.Principal
