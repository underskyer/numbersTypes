@echo off
rem ===========================================================================
rem  Single entry point for sbt in this project (numbersTypes).
rem
rem  Why a script: the full command (java.exe + -Dsbt.* + COURSIER_CACHE) is
rem  easy to copy wrongly - taking only the .jar path and running it directly
rem  fails with "ApplicationFailedException". Here everything is assembled in
rem  code; the caller only names the task.
rem
rem  Why .cmd and not .ps1: ExecutionPolicy blocks local unsigned PowerShell
rem  scripts on this machine. Why ASCII + CRLF: cmd.exe reads batch files in
rem  the OEM codepage and misparses LF-only files.
rem
rem  Usage (arguments are passed to sbt verbatim):
rem    .tools\build.cmd                     -> compile
rem    .tools\build.cmd Test/compile
rem    .tools\build.cmd test
rem    .tools\build.cmd "testOnly numberTypes.XxxSpec"   <- quote tasks with args
rem    .tools\build.cmd clean test                        <- two commands
rem
rem  Exit codes: 0 ok; 90 java.exe missing; 91 sbt launcher missing;
rem  otherwise the sbt exit code ([error] lines explain it).
rem ===========================================================================
setlocal

for %%I in ("%~dp0..") do set "PROJ=%%~fI"
set "JAVA=%USERPROFILE%\.jdks\openjdk-26\bin\java.exe"
if not exist "%JAVA%" (
  for /d %%D in ("%USERPROFILE%\.jdks\openjdk-26*") do if exist "%%~fD\bin\java.exe" set "JAVA=%%~fD\bin\java.exe"
)
set "JAR=%PROJ%\.tools\sbt-launch-2.0.9.jar"

rem sbt treats the CURRENT directory as the project root: without this cd a run
rem from elsewhere tries to create C:\target and dies with AccessDeniedException.
cd /d "%PROJ%"
if errorlevel 1 (
  echo [error] ENV: cannot enter "%PROJ%"
  exit /b 92
)

set "ARGS=%*"
if not defined ARGS set "ARGS=compile"

if not exist "%JAVA%" (
  echo [error] ENV: java not found at "%JAVA%"
  exit /b 90
)
if not exist "%JAR%" (
  echo [error] ENV: sbt launcher not found at "%JAR%"
  exit /b 91
)

set "COURSIER_CACHE=%PROJ%\.sbt\coursier"

rem sbt 2.x does not understand -batch: never add it.
"%JAVA%" -Xmx2g -Dfile.encoding=UTF-8 ^
  "-Dsbt.boot.directory=%PROJ%\.sbt\boot" ^
  "-Dsbt.global.base=%PROJ%\.sbt\global" ^
  "-Dsbt.ivy.home=%PROJ%\.sbt\ivy" ^
  -jar "%JAR%" %ARGS%

set "CODE=%ERRORLEVEL%"
if "%CODE%"=="0" (
  echo [success] %ARGS%: exit 0
) else (
  echo [error] %ARGS%: exit %CODE% -- see [error] lines above
)
exit /b %CODE%
