# 기말고사

- 시간: 12월 15일 (화), 2pm부터 (시간제한 없음)
- 장소: 소프트웨어 실습실 (302동 311-1호)
- 범위:
    + 중간고사 이후범위 (itree, CRIS 등) 를 다룹니다.
    + 그렇지만 중간고사 때 주로 다룬 Rocq의 기본 개념과 원리는 이해하고 계셔야 합니다.
    + itree 관련: 정의 (Ret/Tau/Vis), iter, bind, interp, translate, Fixpoint
    + CRIS iProp 리소스 관련: ghost_map, mono_list
- 형식: Rocq 코드를 직접 작성하여 온라인으로 제출
- 인터넷 접속을 제한하는 [Safe exam browser(SEB)](https://safeexambrowser.org/news_en.html)를 사용할 예정입니다.
- 시험 때 저희가 제공하는 환경 내에서 Rocq 컴파일을 돌려볼 수 있습니다.
    + 환경: 웹버전 VS Code + [vsrocq](https://github.com/rocq-prover/vsrocq) 플러그인 (다른 환경 사용 불가)
    + 시험 때 제공될 SEB 환경에 들어가시면 별다른 설정 없이 바로 사용하실 수 있습니다.

## 준비물

- 학생증 및 신분증
- Windows 혹은 MacOS가 설치된 노트북
    + 혹여 노트북이 없으면 대여를 위해 학사 사무실에 연락하시고, 그마저 여의치 않으시면 조교에게 연락해주세요.
    + 참고로, Linux 계열 운영체제에서는 SEB가 설치되지 않습니다.
- 노트북 충전기
    + 시험장에 미리 오셔서 충전 가능 여부를 확인하시길 바랍니다.

## Useful Materials

- Unicode (∗, ●, ↪, 등등) 입력 방법: https://gitlab.mpi-sws.org/iris/iris/-/blob/master/docs/editor.md?ref_type=heads
- iProp 다루는 tactic들: https://gitlab.mpi-sws.org/iris/iris/-/blob/master/docs/proof_mode.md?ref_type=heads
    + 주로 `iIntros`, `iDestruct`, `iMod`, `iApply`, `iClear` 등이 많이 쓰입니다.
    + 해당 내용은 시험때도 참고하실 수 있습니다.
- CRIS 관련 tactic들: [CRIS_tactics.md](exam/final/CRIS_tactics.md)
    + 해당 내용은 시험때도 참고하실 수 있습니다.
- Memory module 관련:
    + Spec: [MemA.v](CRIS-examples/sequential/imp_system/mem/MemA.v)
    + Tactic: [CRIS_tactics.md](exam/final/CRIS_tactics.md)
        * 구체적인 정의들은 [MemTactics.v](CRIS-examples/sequential/imp_system/mem/MemTactics.v)에 있습니다.
    + 실제 시험때와 같거나 사소한 차이가 있을 수 있습니다.
